/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Fin.VecNotation
public import PricedGrammars.Solver.OneBit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# The split-root family: a witness grammar for depth-`K` coinduction tests

A `K`-step coinductive test, aimed at the bound `2e⁺ ≤ ξ^rel_∞·Γ̄` with `e = x − Γ̄`, asks a
nonnegative potential `ψ` to satisfy `ψ ≤ r + A_q·r + … + A_q^{K−1}·r + A_q^K·ψ`, with
`r = x − Φ(x)` the residual at a supersolution `x` and `A_q` the linear part of
the policy evaluation frozen at `x` (`Skeleton.aqApply`, iterated by
`Skeleton.aqIter`). The test is not a declaration here. This file builds a family of
grammars, the potential `famPsi` and the supersolution `famx` on it, and proves the exact
values and estimates on which the test at the root is read.

The family is the *split root* `Z_N`, three rules at the common scale
`V = 1000·(N + 61)`:

* `Z`  — `700` productions `⟨Y₁⟩`, `300` productions `⟨Y₂⟩`, one terminal escape with a cost;
* `Y₁` — `N + 61` productions `⟨Y₁⟩`, one terminal escape with a cost;
* `Y₂` — `N + 61` productions `⟨Y₂⟩`, one terminal escape with a cost;

the escape costs chosen so that `Γ̄ ≡ V` is an *exact* fixed point, and
`x = (1+ξ^rel)·Γ̄` with `ξ^rel = (17/20, 1, 1/2)`, `ξ^rel_∞ = 1`. The root carries no self-edge
and the two block rules are pure self-loops, so `A_q` is the `3 × 3` matrix with
rows `(0, b₁, b₂)`, `(0, c₁, 0)`, `(0, 0, c₂)` and its iterates have the closed
form `aqIter_root_succ`. Telescoping against that closed form expresses the depth-`K`
inequality at the root through

```text
defZ + b₁·defA·Σ_{i<K−1} c₁ⁱ + b₂·defB·Σ_{i<K−1} c₂ⁱ,
```

where `defZ`, `defA`, `defB` are the depth-one defects. The file proves that the two block defects
are nonpositive and bounded in size uniformly in `N`, that the root defect grows at least linearly
in `N`, and that the truncated geometric sums are at most their length.

It is a shared object: `ChargedClusterFamilyWitness` reads these estimates to state the failure of
the depth-`K` test at the root in the charged frame.

## Main definitions

* `famGraph`, `famSolvedCharge`, `famx` — the family, its exact fixed point `Γ̄ ≡ V` and the
  supersolution `x = (1+ξ^rel)Γ̄`.
* `famJe`, `famPsi`, `famr` — `J·e`, the coinductive potential
  `ψ₂ = max(e − ξ^rel_∞·Γ̄/2, e − Je, 0)` at `ξ^rel_∞ = 1`, and the residual `r = x − Φ(x)`.
* `bA`, `bB`, `cA`, `cB` — the four nonzero entries of `A_q`.
* `sA`, `sB` — the escape-scaled block constants, pinched between explicit
  rationals uniformly in `N`.
* `defZ`, `defA`, `defB` — the depth-one defects at the three rules.

## Main results

* `isFixedPoint_famSolvedCharge` — `Γ̄ ≡ V` is an exact fixed point.
* `Phi_famx_lt`, `famSolvedCharge_le_famx`, `sub_famSolvedCharge_le_one_mul`,
  `famSolvedCharge_pos` — `x` is a strict supersolution inside the `ξ^rel_∞`-cap above `Γ̄`,
  and `Γ̄` is strictly positive (admissibility of each member is
  `ClusterFamilyWitness.famGraph_isAdmissibleGrammar`, in `ChargedClusterFamilyWitness`).
* `aqApply_root`, `aqApply_slow`, `aqApply_fast`, `aqIter_root_succ` — the three
  rows of `A_q` and the closed form of its iterates at a self-edge-free root
  whose children are pure self-loops.
* `defZ_ge`, `defA_nonpos`, `defA_ge`, `defB_nonpos`, `defB_ge` — the five
  estimates, uniform in `N`; `bA_defA_ge`, `bB_defB_ge` — the weighted block defects are
  bounded below uniformly in `N`.
* `geomA_le`, `geomB_le`, `geomA_mul`, `geomB_mul` — the truncated geometric sums are at most
  their length, and their telescoping identities.

## Modeling decisions

* **A witness family of grammars.** The grammar `famGraph N` is a hand-built three-rule
  `Skeleton (Fin 3)`, indexed by `N : ℕ`; it exists to probe a certification test,
  not to describe a class of grammars.
* **The charge.** The operator is the charged operator `Skeleton.Φ` at the step charge
  `1 + cost`; the escape costs are chosen, nonnegative, so that `Γ̄ ≡ V` is an exact fixed point.
* **One potential, one supersolution.** The objects are the specific potential `famPsi`
  (`ψ₂` at `ξ^rel_∞ = 1`), the specific supersolution `famx` and the linear part of the policy
  evaluation frozen there (`Skeleton.aqIter`).

## Scope

A witness family and its estimates. The file does not state, as a theorem, that the `K`-step
inequality with the potential `ψ₂` fails at the root of `Z_N` at any depth: it proves the closed
form of `A_q`'s iterates and the defect and geometric-sum estimates, not their combination. It is
not shown that no other potential, supersolution, cap `ξ^rel_∞` or certification test succeeds on
the family, nor that the target bound `2e⁺ ≤ ξ^rel_∞·Γ̄` itself fails there. The family is at the
step charge; every rule of every member has a terminal escape production, and the member's fixed
point is exact and strictly positive (`isFixedPoint_famSolvedCharge`, `famSolvedCharge_pos`).

## Implementation notes

Everything is exact rational arithmetic on `ℝ` with a symbolic block size; the sums over the
productions of a rule reduce to two- or three-term expressions (`sum_block`, `sum_root`).
The block size is written `N + 61` so that the escape costs are nonnegative and
the five estimates hold with no side hypothesis: the family is indexed by all of
`ℕ`.

The uniform estimates are obtained by pinching `sA` and `sB` between explicit
rationals and the root's reciprocal-value sum between `551/V` and
`551/V + 1000/V²`; the defect inequalities are then polynomial in the block size.

## References

* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press (1960)
* D. Sangiorgi, *Introduction to Bisimulation and Coinduction*, Cambridge
  University Press (2011)

## Tags

skeleton, coinduction, witness, policy iteration, supersolution,
harmonic mean
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ClusterFamilyWitness

/-! ### Block-sum collapses -/

/-- A function on `Fin (M+1)` constant on `[0,M)` and at `M` sums to `M*a + b`. -/
lemma sum_block (M : ℕ) (a b : ℝ) (f : Fin (M + 1) → ℝ)
    (hf : ∀ p : Fin (M + 1), f p = if (p : ℕ) < M then a else b) :
    ∑ p : Fin (M + 1), f p = (M : ℝ)*a + b := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin M, f i.castSucc = a := by
    intro i; rw [hf]; simp [i.isLt]
  have h2 : f (Fin.last M) = b := by rw [hf]; simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i), h2, Finset.sum_const]
  simp

/-- A function on `Fin 1001` constant on the three blocks sums to `700a + 300b + c`. -/
lemma sum_root (a b c : ℝ) (f : Fin 1001 → ℝ)
    (hf : ∀ p : Fin 1001, f p
      = if (p : ℕ) < 700 then a else if (p : ℕ) < 1000 then b else c) :
    ∑ p : Fin 1001, f p = 700*a + 300*b + c := by
  classical
  set g : ℕ → ℝ := fun i => if i < 700 then a else if i < 1000 then b else c with hg
  have hfg : ∑ p : Fin 1001, f p = ∑ i ∈ Finset.range 1001, g i := by
    rw [← Fin.sum_univ_eq_sum_range g 1001]
    exact Finset.sum_congr rfl fun p _ => hf p
  rw [hfg, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive g (by norm_num : (0:ℕ) ≤ 700) (by norm_num : (700:ℕ) ≤ 1001)]
  rw [← Finset.sum_Ico_consecutive g (by norm_num : (700:ℕ) ≤ 1000) (by norm_num : (1000:ℕ) ≤ 1001)]
  have s1 : ∑ i ∈ Finset.Ico 0 700, g i = 700*a := by
    have h : ∀ i ∈ Finset.Ico 0 700, g i = a := by
      intro i hi; simp only [Finset.mem_Ico] at hi; simp only [hg, if_pos hi.2]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico]
    norm_num
  have s2 : ∑ i ∈ Finset.Ico 700 1000, g i = 300*b := by
    have h : ∀ i ∈ Finset.Ico 700 1000, g i = b := by
      intro i hi; simp only [Finset.mem_Ico] at hi
      simp only [hg, if_neg (by omega : ¬ i < 700), if_pos hi.2]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico]
    norm_num
  have s3 : ∑ i ∈ Finset.Ico 1000 1001, g i = c := by
    have h : ∀ i ∈ Finset.Ico 1000 1001, g i = c := by
      intro i hi; simp only [Finset.mem_Ico] at hi
      simp only [hg, if_neg (by omega : ¬ i < 700), if_neg (by omega : ¬ i < 1000)]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico]
    norm_num
  rw [s1, s2, s3]
  ring

/-- The common scale `V = 1000·(N + 61)` of the member indexed by `N`. -/
noncomputable def blockScale (N : ℕ) : ℝ := 1000 * ((N : ℝ) + 61)

/-- The common scale is at least `61000`. -/
lemma blockScale_ge (N : ℕ) : (61000 : ℝ) ≤ blockScale N := by
  have : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  unfold blockScale; linarith

/-- Reciprocal escape charge at a block rule, chosen so that `Γ̄ ≡ V` solves exactly. -/
noncomputable def invEscBlock (N : ℕ) : ℝ :=
  ((N : ℝ) + 62)/(blockScale N) - ((N : ℝ) + 61)/(blockScale N + 1)

/-- Reciprocal escape charge at the root, chosen so that `Γ̄ ≡ V` solves exactly. -/
noncomputable def invEscRoot (N : ℕ) : ℝ :=
  1001/(blockScale N) - 1000/(blockScale N + 1)

/-- Closed form of the block reciprocal escape charge. -/
lemma invEscBlock_eq (N : ℕ) :
    invEscBlock N = (blockScale N + (N:ℝ) + 62)/(blockScale N * (blockScale N + 1)) := by
  have h1 : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h2 : (0:ℝ) < blockScale N + 1 := by linarith
  unfold invEscBlock
  field_simp
  ring

/-- Closed form of the root reciprocal escape charge. -/
lemma invEscRoot_eq (N : ℕ) :
    invEscRoot N = (blockScale N + 1001)/(blockScale N * (blockScale N + 1)) := by
  have h1 : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h2 : (0:ℝ) < blockScale N + 1 := by linarith
  unfold invEscRoot
  field_simp
  ring

/-- The block reciprocal escape charge is positive. -/
lemma invEscBlock_pos (N : ℕ) : 0 < invEscBlock N := by
  have h1 : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  rw [invEscBlock_eq]
  apply div_pos <;> nlinarith

/-- The root reciprocal escape charge is positive. -/
lemma invEscRoot_pos (N : ℕ) : 0 < invEscRoot N := by
  have h1 : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  rw [invEscRoot_eq]
  apply div_pos <;> nlinarith

/-- The block reciprocal escape charge is at most `1`, so its escape cost is nonnegative. -/
lemma invEscBlock_le_one (N : ℕ) : invEscBlock N ≤ 1 := by
  have h1 : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  rw [invEscBlock_eq, div_le_one (by nlinarith)]
  nlinarith

/-- The root reciprocal escape charge is at most `1`, so its escape cost is nonnegative. -/
lemma invEscRoot_le_one (N : ℕ) : invEscRoot N ≤ 1 := by
  have h1 : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  rw [invEscRoot_eq, div_le_one (by nlinarith)]
  nlinarith

/-- number of productions at each rule: `1001` at the root, `N+62` at each block rule -/
def productionCount (N : ℕ) (R : Fin 3) : ℕ := if R = 0 then 1001 else N + 62

/-- The split-root family skeleton. -/
noncomputable def famGraph (N : ℕ) : Skeleton (Fin 3) where
  Production := fun R => Fin (productionCount N R)
  eFin := fun R => inferInstanceAs (Fintype (Fin (productionCount N R)))
  nonempty := fun _ => ⟨⟨0, by unfold productionCount; split <;> omega⟩⟩
  mult := fun R p S =>
    if R = 0 then
      (if (p : ℕ) < 700 then (if S = 1 then 1 else 0)
       else if (p : ℕ) < 1000 then (if S = 2 then 1 else 0) else 0)
    else if R = 1 then (if (p : ℕ) < N + 61 then (if S = 1 then 1 else 0) else 0)
    else (if (p : ℕ) < N + 61 then (if S = 2 then 1 else 0) else 0)
  cost := fun R p =>
    if R = 0 then (if (p : ℕ) < 1000 then 0 else (invEscRoot N)⁻¹ - 1)
    else (if (p : ℕ) < N + 61 then 0 else (invEscBlock N)⁻¹ - 1)
  cost_nonneg := by
    intro R p
    split_ifs
    · exact le_refl 0
    · exact sub_nonneg.mpr (one_le_inv_iff₀.mpr ⟨invEscRoot_pos N, invEscRoot_le_one N⟩)
    · exact le_refl 0
    · exact sub_nonneg.mpr (one_le_inv_iff₀.mpr ⟨invEscBlock_pos N, invEscBlock_le_one N⟩)

/-- The root has `1001` productions. -/
lemma n_root (N : ℕ) : (famGraph N).n 0 = 1001 := by
  change Fintype.card (Fin (productionCount N 0)) = 1001
  rw [Fintype.card_fin]
  simp [productionCount]

/-- The block rule `1` has `N + 62` productions. -/
lemma n_slow (N : ℕ) : (famGraph N).n 1 = N + 62 := by
  change Fintype.card (Fin (productionCount N 1)) = N + 62
  rw [Fintype.card_fin]
  simp [productionCount]

/-- The block rule `2` has `N + 62` productions. -/
lemma n_fast (N : ℕ) : (famGraph N).n 2 = N + 62 := by
  change Fintype.card (Fin (productionCount N 2)) = N + 62
  rw [Fintype.card_fin]
  simp [productionCount]

/-! ### The fixed point, the supersolution, and the values through the productions -/

/-- The exact fixed point `Γ̄ ≡ V`. -/
noncomputable def famSolvedCharge (N : ℕ) : Fin 3 → ℝ := fun _ => blockScale N

/-- The supersolution `x = (1+ξ^rel)Γ̄`, `ξ^rel = (17/20, 1, 1/2)`. -/
noncomputable def famx (N : ℕ) : Fin 3 → ℝ :=
  ![37/20 * blockScale N, 2 * blockScale N, 3/2 * blockScale N]

/-- The supersolution at the root. -/
lemma famx_zero (N : ℕ) : famx N 0 = 37/20 * blockScale N := rfl
/-- The supersolution at the block rule `1`. -/
lemma famx_one (N : ℕ) : famx N 1 = 2 * blockScale N := rfl
/-- The supersolution at the block rule `2`. -/
lemma famx_two (N : ℕ) : famx N 2 = 3/2 * blockScale N := rfl

/-- Values through the productions at the root in the state `Γ̄`. -/
lemma stepProdCharge_root (N : ℕ) (p : Fin 1001) :
    (famGraph N).stepProdCharge (R := 0) (famSolvedCharge N) p
      = if (p : ℕ) < 1000 then 1 + blockScale N else (invEscRoot N)⁻¹ := by
  change (1 : ℝ) + (famGraph N).cost 0 p
      + ∑ S, ((famGraph N).mult 0 p S : ℝ) * famSolvedCharge N S = _
  rw [Fin.sum_univ_three]
  rcases lt_or_ge (p : ℕ) 700 with h1 | h1
  · have h2 : (p : ℕ) < 1000 := by omega
    simp [famGraph, famSolvedCharge, h1, h2]
  · rcases lt_or_ge (p : ℕ) 1000 with h2 | h2
    · have h1' : ¬ (p : ℕ) < 700 := by omega
      simp [famGraph, famSolvedCharge, h1', h2]
    · have h1' : ¬ (p : ℕ) < 700 := by omega
      have h2' : ¬ (p : ℕ) < 1000 := by omega
      simp [famGraph, famSolvedCharge, h1', h2']

/-- Values through the productions at the root in the state `x`. -/
lemma wx_root (N : ℕ) (p : Fin 1001) :
    (famGraph N).stepProdCharge (R := 0) (famx N) p
      = if (p : ℕ) < 700 then 1 + 2*blockScale N
        else if (p : ℕ) < 1000 then 1 + 3/2*blockScale N else (invEscRoot N)⁻¹ := by
  change (1 : ℝ) + (famGraph N).cost 0 p
      + ∑ S, ((famGraph N).mult 0 p S : ℝ) * famx N S = _
  rw [Fin.sum_univ_three]
  rcases lt_or_ge (p : ℕ) 700 with h1 | h1
  · have h2 : (p : ℕ) < 1000 := by omega
    simp [famGraph, famx, h1, h2]
  · rcases lt_or_ge (p : ℕ) 1000 with h2 | h2
    · have h1' : ¬ (p : ℕ) < 700 := by omega
      simp [famGraph, famx, h1', h2]
    · have h1' : ¬ (p : ℕ) < 700 := by omega
      have h2' : ¬ (p : ℕ) < 1000 := by omega
      simp [famGraph, famx, h1', h2']

/-- Values through the productions at the block rule `1` in the state `Γ̄`. -/
lemma stepProdCharge_slow (N : ℕ) (p : Fin (N + 61 + 1)) :
    (famGraph N).stepProdCharge (R := 1) (famSolvedCharge N) p
      = if (p : ℕ) < N + 61 then 1 + blockScale N else (invEscBlock N)⁻¹ := by
  change (1 : ℝ) + (famGraph N).cost 1 p
      + ∑ S, ((famGraph N).mult 1 p S : ℝ) * famSolvedCharge N S = _
  rw [Fin.sum_univ_three]
  rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
  · simp [famGraph, famSolvedCharge, h1]
  · have h1' : ¬ (p : ℕ) < N + 61 := by omega
    simp [famGraph, famSolvedCharge, h1']

/-- Values through the productions at the block rule `2` in the state `Γ̄`. -/
lemma stepProdCharge_fast (N : ℕ) (p : Fin (N + 61 + 1)) :
    (famGraph N).stepProdCharge (R := 2) (famSolvedCharge N) p
      = if (p : ℕ) < N + 61 then 1 + blockScale N else (invEscBlock N)⁻¹ := by
  change (1 : ℝ) + (famGraph N).cost 2 p
      + ∑ S, ((famGraph N).mult 2 p S : ℝ) * famSolvedCharge N S = _
  rw [Fin.sum_univ_three]
  rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
  · simp [famGraph, famSolvedCharge, h1]
  · have h1' : ¬ (p : ℕ) < N + 61 := by omega
    simp [famGraph, famSolvedCharge, h1']

/-- Values through the productions at the block rule `1` in the state `x`. -/
lemma wx_slow (N : ℕ) (p : Fin (N + 61 + 1)) :
    (famGraph N).stepProdCharge (R := 1) (famx N) p
      = if (p : ℕ) < N + 61 then 1 + 2*blockScale N else (invEscBlock N)⁻¹ := by
  change (1 : ℝ) + (famGraph N).cost 1 p
      + ∑ S, ((famGraph N).mult 1 p S : ℝ) * famx N S = _
  rw [Fin.sum_univ_three]
  rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
  · simp [famGraph, famx, h1]
  · have h1' : ¬ (p : ℕ) < N + 61 := by omega
    simp [famGraph, famx, h1']

/-- Values through the productions at the block rule `2` in the state `x`. -/
lemma wx_fast (N : ℕ) (p : Fin (N + 61 + 1)) :
    (famGraph N).stepProdCharge (R := 2) (famx N) p
      = if (p : ℕ) < N + 61 then 1 + 3/2*blockScale N else (invEscBlock N)⁻¹ := by
  change (1 : ℝ) + (famGraph N).cost 2 p
      + ∑ S, ((famGraph N).mult 2 p S : ℝ) * famx N S = _
  rw [Fin.sum_univ_three]
  rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
  · simp [famGraph, famx, h1]
  · have h1' : ¬ (p : ℕ) < N + 61 := by omega
    simp [famGraph, famx, h1']

/-! ### Reciprocal-value sums -/

lemma sum_inv_stepProdCharge_root (N : ℕ) :
    ∑ p : (famGraph N).Production 0,
        ((famGraph N).stepProdCharge (famSolvedCharge N) p)⁻¹ = 1001 / blockScale N := by
  have hV : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h : ∑ p : Fin 1001, ((famGraph N).stepProdCharge (R := 0) (famSolvedCharge N) p)⁻¹
      = 700 * (1 + blockScale N)⁻¹ + 300 * (1 + blockScale N)⁻¹ + invEscRoot N :=
    sum_root _ _ _ _ (fun p => by
        rw [stepProdCharge_root]; split_ifs with h1 h2 <;> first | omega | simp)
  change ∑ p : Fin 1001, ((famGraph N).stepProdCharge (R :=
      0) (famSolvedCharge N) p)⁻¹ = _
  rw [h, invEscRoot]
  field_simp
  ring

/-- The reciprocal-value sum at the block rule `1` in the state `Γ̄`. -/
lemma sum_inv_stepProdCharge_slow (N : ℕ) :
    ∑ p : (famGraph N).Production 1, ((famGraph N).stepProdCharge (famSolvedCharge N) p)⁻¹
      = ((N : ℝ) + 62) / blockScale N := by
  have hV : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h : ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R :=
      1) (famSolvedCharge N) p)⁻¹
      = ((N:ℝ) + 61) * (1 + blockScale N)⁻¹ + (invEscBlock N) := by
    have := sum_block (N + 61) ((1 + blockScale N)⁻¹) (invEscBlock N)
      (fun p : Fin (N + 61 + 1) => ((famGraph N).stepProdCharge (R :=
          1) (famSolvedCharge N) p)⁻¹)
      (fun p => by rw [stepProdCharge_slow]; split_ifs <;> simp)
    rw [this]; push_cast; ring
  change ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R :=
      1) (famSolvedCharge N) p)⁻¹ = _
  rw [h, invEscBlock]
  field_simp
  ring

/-- The reciprocal-value sum at the block rule `2` in the state `Γ̄` (the same as at rule `1`). -/
lemma sum_inv_stepProdCharge_fast (N : ℕ) :
    ∑ p : (famGraph N).Production 2, ((famGraph N).stepProdCharge (famSolvedCharge N) p)⁻¹
      = ((N : ℝ) + 62) / blockScale N := by
  have hV : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h : ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R :=
      2) (famSolvedCharge N) p)⁻¹
      = ((N:ℝ) + 61) * (1 + blockScale N)⁻¹ + (invEscBlock N) := by
    have := sum_block (N + 61) ((1 + blockScale N)⁻¹) (invEscBlock N)
      (fun p : Fin (N + 61 + 1) => ((famGraph N).stepProdCharge (R :=
          2) (famSolvedCharge N) p)⁻¹)
      (fun p => by rw [stepProdCharge_fast]; split_ifs <;> simp)
    rw [this]; push_cast; ring
  change ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R :=
      2) (famSolvedCharge N) p)⁻¹ = _
  rw [h, invEscBlock]
  field_simp
  ring

/-- **`Γ̄ ≡ V` is an exact fixed point** of the family's charged operator. -/
theorem isFixedPoint_famSolvedCharge (N : ℕ) : (famGraph N).IsFixedPoint
    (famSolvedCharge N) := by
  have hV : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  intro R
  fin_cases R
  · change (famGraph N).Φ (famSolvedCharge N) 0 = blockScale N
    rw [Skeleton.Φ, sum_inv_stepProdCharge_root, n_root]
    push_cast
    field_simp
  · change (famGraph N).Φ (famSolvedCharge N) 1 = blockScale N
    rw [Skeleton.Φ, sum_inv_stepProdCharge_slow, n_slow]
    push_cast
    field_simp
  · change (famGraph N).Φ (famSolvedCharge N) 2 = blockScale N
    rw [Skeleton.Φ, sum_inv_stepProdCharge_fast, n_fast]
    push_cast
    field_simp

/-! ### The reciprocal-value sums at `x` -/

/-- The reciprocal-value sum at the root rule `0` in the state `x`: the two blocks of
children contribute `700/(1 + 2·V)` and `300/(1 + 3V/2)`, the escape its chosen reciprocal. -/
noncomputable def sxRoot (N : ℕ) : ℝ :=
  700/(1 + 2*blockScale N) + 300/(1 + 3/2*blockScale N) + invEscRoot N

/-- The reciprocal-value sum at the block rule `1` in the state `x`. -/
noncomputable def sxSlow (N : ℕ) : ℝ :=
  ((N:ℝ) + 61)/(1 + 2*blockScale N) + invEscBlock N

/-- The reciprocal-value sum at the block rule `2` in the state `x`. -/
noncomputable def sxFast (N : ℕ) : ℝ :=
  ((N:ℝ) + 61)/(1 + 3/2*blockScale N) + invEscBlock N

/-- The reciprocal-value sum at the root in the state `x`. -/
lemma sum_inv_wx_root (N : ℕ) :
    ∑ p : (famGraph N).Production 0, ((famGraph N).stepProdCharge (famx N) p)⁻¹ = sxRoot N
        := by
  have h : ∑ p : Fin 1001, ((famGraph N).stepProdCharge (R := 0) (famx N) p)⁻¹
      = 700 * (1 + 2*blockScale N)⁻¹ + 300 * (1 + 3/2*blockScale N)⁻¹ + invEscRoot N :=
    sum_root _ _ _ _ (fun p => by rw [wx_root]; split_ifs <;> first | omega | simp)
  change ∑ p : Fin 1001, ((famGraph N).stepProdCharge (R := 0) (famx N) p)⁻¹ = _
  rw [h, sxRoot]
  simp [div_eq_mul_inv]

/-- The reciprocal-value sum at the block rule `1` in the state `x`. -/
lemma sum_inv_wx_slow (N : ℕ) :
    ∑ p : (famGraph N).Production 1, ((famGraph N).stepProdCharge (famx N) p)⁻¹ = sxSlow N
        := by
  have h : ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R := 1) (famx N) p)⁻¹
      = ((N:ℝ) + 61) * (1 + 2*blockScale N)⁻¹ + invEscBlock N := by
    have := sum_block (N + 61) ((1 + 2*blockScale N)⁻¹) (invEscBlock N)
      (fun p : Fin (N + 61 + 1) => ((famGraph N).stepProdCharge (R := 1) (famx N) p)⁻¹)
      (fun p => by rw [wx_slow]; split_ifs <;> simp)
    rw [this]; push_cast; ring
  change ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R := 1) (famx N) p)⁻¹ = _
  rw [h, sxSlow]
  simp [div_eq_mul_inv]

/-- The reciprocal-value sum at the block rule `2` in the state `x`. -/
lemma sum_inv_wx_fast (N : ℕ) :
    ∑ p : (famGraph N).Production 2, ((famGraph N).stepProdCharge (famx N) p)⁻¹ = sxFast N
        := by
  have h : ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R := 2) (famx N) p)⁻¹
      = ((N:ℝ) + 61) * (1 + 3/2*blockScale N)⁻¹ + invEscBlock N := by
    have := sum_block (N + 61) ((1 + 3/2*blockScale N)⁻¹) (invEscBlock N)
      (fun p : Fin (N + 61 + 1) => ((famGraph N).stepProdCharge (R := 2) (famx N) p)⁻¹)
      (fun p => by rw [wx_fast]; split_ifs <;> simp)
    rw [this]; push_cast; ring
  change ∑ p : Fin (N + 61 + 1), ((famGraph N).stepProdCharge (R := 2) (famx N) p)⁻¹ = _
  rw [h, sxFast]
  simp [div_eq_mul_inv]

/-- Closed form of `Φ(x)` at the root. -/
lemma Phix_root (N : ℕ) : (famGraph N).Φ (famx N) 0 = 1001 / sxRoot N := by
  rw [Skeleton.Φ, sum_inv_wx_root, n_root]
  norm_num

/-- Closed form of `Φ(x)` at the block rule `1`. -/
lemma Phix_slow (N : ℕ) : (famGraph N).Φ (famx N) 1 = ((N:ℝ) + 62) / sxSlow N := by
  rw [Skeleton.Φ, sum_inv_wx_slow, n_slow]
  push_cast
  ring_nf

/-- Closed form of `Φ(x)` at the block rule `2`. -/
lemma Phix_fast (N : ℕ) : (famGraph N).Φ (famx N) 2 = ((N:ℝ) + 62) / sxFast N := by
  rw [Skeleton.Φ, sum_inv_wx_fast, n_fast]
  push_cast
  ring_nf

/-! ### The solver Jacobian at the fixed point, and `Je` -/

lemma P_root (N : ℕ) (p : Fin 1001) :
    (famGraph N).P (R := 0) (famSolvedCharge N) p
      = blockScale N / (1001 * (famGraph N).stepProdCharge (R :=
          0) (famSolvedCharge N) p) := by
  change famSolvedCharge N 0 / ((((famGraph N).n 0 : ℕ) : ℝ)
      * (famGraph N).stepProdCharge (R := 0) (famSolvedCharge N) p) = _
  rw [n_root]
  norm_num [famSolvedCharge]

/-- The harmonic assignment at the block rule `1` in the state `Γ̄`. -/
lemma P_slow (N : ℕ) (p : Fin (N + 61 + 1)) :
    (famGraph N).P (R := 1) (famSolvedCharge N) p
      = blockScale N / (((N:ℝ) + 62) * (famGraph N).stepProdCharge (R :=
          1) (famSolvedCharge N) p) := by
  change famSolvedCharge N 1 / ((((famGraph N).n 1 : ℕ) : ℝ)
      * (famGraph N).stepProdCharge (R := 1) (famSolvedCharge N) p) = _
  rw [n_slow]
  push_cast
  norm_num [famSolvedCharge]

/-- The harmonic assignment at the block rule `2` in the state `Γ̄`. -/
lemma P_fast (N : ℕ) (p : Fin (N + 61 + 1)) :
    (famGraph N).P (R := 2) (famSolvedCharge N) p
      = blockScale N / (((N:ℝ) + 62) * (famGraph N).stepProdCharge (R :=
          2) (famSolvedCharge N) p) := by
  change famSolvedCharge N 2 / ((((famGraph N).n 2 : ℕ) : ℝ)
      * (famGraph N).stepProdCharge (R := 2) (famSolvedCharge N) p) = _
  rw [n_fast]
  push_cast
  norm_num [famSolvedCharge]

/-- The Jacobian entry from the root to the block rule `1`. -/
lemma jac_01 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 0 1
    = 1001 * (700 * (blockScale N / (1001 * (1 + blockScale N)))^2) := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 0 : ℕ) : ℝ) * ∑ p : Fin 1001,
      (famGraph N).P (R := 0) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 0 p 1 : ℕ) : ℝ) = _
  rw [n_root]
  have h := sum_root ((blockScale N / (1001 * (1 + blockScale N)))^2) 0 0
    (fun p : Fin 1001 => (famGraph N).P (R := 0) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 0 p 1 : ℕ) : ℝ))
    (fun p => by
      rw [P_root, stepProdCharge_root]
      rcases lt_or_ge (p : ℕ) 700 with h1 | h1
      · have h2 : (p : ℕ) < 1000 := by omega
        simp [famGraph, h1, h2]
      · rcases lt_or_ge (p : ℕ) 1000 with h2 | h2
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          simp [famGraph, h1', h2]
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          have h2' : ¬ (p : ℕ) < 1000 := by omega
          simp [famGraph, h1', h2'])
  rw [h]
  push_cast
  ring

/-- The Jacobian entry from the root to the block rule `2`. -/
lemma jac_02 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 0 2
    = 1001 * (300 * (blockScale N / (1001 * (1 + blockScale N)))^2) := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 0 : ℕ) : ℝ) * ∑ p : Fin 1001,
      (famGraph N).P (R := 0) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 0 p 2 : ℕ) : ℝ) = _
  rw [n_root]
  have h := sum_root 0 ((blockScale N / (1001 * (1 + blockScale N)))^2) 0
    (fun p : Fin 1001 => (famGraph N).P (R := 0) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 0 p 2 : ℕ) : ℝ))
    (fun p => by
      rw [P_root, stepProdCharge_root]
      rcases lt_or_ge (p : ℕ) 700 with h1 | h1
      · have h2 : (p : ℕ) < 1000 := by omega
        simp [famGraph, h1, h2]
      · rcases lt_or_ge (p : ℕ) 1000 with h2 | h2
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          simp [famGraph, h1', h2]
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          have h2' : ¬ (p : ℕ) < 1000 := by omega
          simp [famGraph, h1', h2'])
  rw [h]
  push_cast
  ring

/-- The Jacobian entry from the root to itself, which vanishes: the root has no self-edge. -/
lemma jac_00 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 0 0 = 0 := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 0 : ℕ) : ℝ) * ∑ p : Fin 1001,
      (famGraph N).P (R := 0) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 0 p 0 : ℕ) : ℝ) = _
  have h := sum_root 0 0 0
    (fun p : Fin 1001 => (famGraph N).P (R := 0) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 0 p 0 : ℕ) : ℝ))
    (fun p => by
      rcases lt_or_ge (p : ℕ) 700 with h1 | h1
      · have _h2 : (p : ℕ) < 1000 := by omega
        simp [famGraph, h1]
      · rcases lt_or_ge (p : ℕ) 1000 with h2 | h2
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          simp [famGraph, h1', h2]
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          have h2' : ¬ (p : ℕ) < 1000 := by omega
          simp [famGraph, h1', h2'])
  rw [h]
  ring

/-- The Jacobian entry from the block rule `1` to the root, which vanishes. -/
lemma jac_10 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 1 0
    = 0 := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 1 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      (famGraph N).P (R := 1) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 1 p 0 : ℕ) : ℝ) = _
  rw [n_slow]
  have h := sum_block (N + 61) 0 0
    (fun p : Fin (N + 61 + 1) => (famGraph N).P (R := 1) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 1 p 0 : ℕ) : ℝ))
    (fun p => by
      rw [P_slow, stepProdCharge_slow]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h]
  push_cast
  ring

/-- The Jacobian entry of the block rule `1` at itself. -/
lemma jac_11 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 1 1
    = ((N:ℝ) + 62) * (((N:ℝ) + 61) * (blockScale N / (((N:ℝ) + 62) * (1 + blockScale N)))^2) := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 1 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      (famGraph N).P (R := 1) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 1 p 1 : ℕ) : ℝ) = _
  rw [n_slow]
  have h := sum_block (N + 61) ((blockScale N / (((N:ℝ) + 62) * (1 + blockScale N)))^2) 0
    (fun p : Fin (N + 61 + 1) => (famGraph N).P (R := 1) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 1 p 1 : ℕ) : ℝ))
    (fun p => by
      rw [P_slow, stepProdCharge_slow]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h]
  push_cast
  ring

/-- The Jacobian entry from the block rule `1` to the block rule `2`, which vanishes. -/
lemma jac_12 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 1 2
    = 0 := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 1 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      (famGraph N).P (R := 1) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 1 p 2 : ℕ) : ℝ) = _
  rw [n_slow]
  have h := sum_block (N + 61) 0 0
    (fun p : Fin (N + 61 + 1) => (famGraph N).P (R := 1) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 1 p 2 : ℕ) : ℝ))
    (fun p => by
      rw [P_slow, stepProdCharge_slow]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h]
  push_cast
  ring

/-- The Jacobian entry from the block rule `2` to the root, which vanishes. -/
lemma jac_20 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 2 0
    = 0 := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 2 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      (famGraph N).P (R := 2) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 2 p 0 : ℕ) : ℝ) = _
  rw [n_fast]
  have h := sum_block (N + 61) 0 0
    (fun p : Fin (N + 61 + 1) => (famGraph N).P (R := 2) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 2 p 0 : ℕ) : ℝ))
    (fun p => by
      rw [P_fast, stepProdCharge_fast]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h]
  push_cast
  ring

/-- The Jacobian entry from the block rule `2` to the block rule `1`, which vanishes. -/
lemma jac_21 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 2 1
    = 0 := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 2 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      (famGraph N).P (R := 2) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 2 p 1 : ℕ) : ℝ) = _
  rw [n_fast]
  have h := sum_block (N + 61) 0 0
    (fun p : Fin (N + 61 + 1) => (famGraph N).P (R := 2) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 2 p 1 : ℕ) : ℝ))
    (fun p => by
      rw [P_fast, stepProdCharge_fast]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h]
  push_cast
  ring

/-- The Jacobian entry of the block rule `2` at itself. -/
lemma jac_22 (N : ℕ) : (famGraph N).jacMatrix (famSolvedCharge N) 2 2
    = ((N:ℝ) + 62) * (((N:ℝ) + 61) * (blockScale N / (((N:ℝ) + 62) * (1 + blockScale N)))^2) := by
  rw [Skeleton.jacMatrix_apply]
  change (((famGraph N).n 2 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      (famGraph N).P (R := 2) (famSolvedCharge N) p ^ 2
        * (((famGraph N).mult 2 p 2 : ℕ) : ℝ) = _
  rw [n_fast]
  have h := sum_block (N + 61) ((blockScale N / (((N:ℝ) + 62) * (1 + blockScale N)))^2) 0
    (fun p : Fin (N + 61 + 1) => (famGraph N).P (R := 2) (famSolvedCharge N) p ^ 2
      * (((famGraph N).mult 2 p 2 : ℕ) : ℝ))
    (fun p => by
      rw [P_fast, stepProdCharge_fast]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h]
  push_cast
  ring

/-! ### `Je`, the coinductive potential, and the residual -/

/-- `Je = J·e` with `e = x − Γ̄`. -/
noncomputable def famJe (N : ℕ) (R : Fin 3) : ℝ :=
  ∑ S, (famGraph N).jacMatrix (famSolvedCharge N) R S * (famx N S - famSolvedCharge N S)

/-- The coinductive potential `ψ₂ = max(e − ξ^rel_∞·Γ̄/2, e − Je, 0)` at `ξ^rel_∞ = 1`. -/
noncomputable def famPsi (N : ℕ) (R : Fin 3) : ℝ :=
  max (famx N R - famSolvedCharge N R - 1 * famSolvedCharge N R / 2)
    (max (famx N R - famSolvedCharge N R - famJe N R) 0)

/-- The residual `r = x − Φ(x)`. -/
noncomputable def famr (N : ℕ) (R : Fin 3) : ℝ :=
  famx N R - (famGraph N).Φ (famx N) R

/-- Closed form of `Je` at the root. -/
lemma famJe_root (N : ℕ) : famJe N 0
    = 850 * blockScale N ^ 3 / (1001 * (1 + blockScale N)^2) := by
  have hV : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h1 : (0:ℝ) < 1 + blockScale N := by linarith
  unfold famJe
  rw [Fin.sum_univ_three, jac_00, jac_01, jac_02]
  have e0 : famx N 0 - famSolvedCharge N 0 = 17/20 * blockScale N := by
    simp only [famx_zero, famSolvedCharge]; ring
  have e1 : famx N 1 - famSolvedCharge N 1 = blockScale N := by
      simp only [famx_one, famSolvedCharge]; ring
  have e2 : famx N 2 - famSolvedCharge N 2 = blockScale N / 2 := by
      simp only [famx_two, famSolvedCharge]; ring
  rw [e0, e1, e2]
  field_simp
  ring

/-- Closed form of `Je` at the block rule `1`. -/
lemma famJe_slow (N : ℕ) : famJe N 1
    = ((N:ℝ) + 61) * blockScale N ^ 3 / (((N:ℝ) + 62) * (1 + blockScale N)^2) := by
  have hV : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h1 : (0:ℝ) < 1 + blockScale N := by linarith
  have h2 : (0:ℝ) < (N:ℝ) + 62 := by positivity
  unfold famJe
  rw [Fin.sum_univ_three, jac_10, jac_11, jac_12]
  have e1 : famx N 1 - famSolvedCharge N 1 = blockScale N := by
      simp only [famx_one, famSolvedCharge]; ring
  rw [e1]
  field_simp
  ring

/-- Closed form of `Je` at the block rule `2`. -/
lemma famJe_fast (N : ℕ) : famJe N 2
    = ((N:ℝ) + 61) * blockScale N ^ 3 / (2 * ((N:ℝ) + 62) * (1 + blockScale N)^2) := by
  have hV : (0:ℝ) < blockScale N := by have := blockScale_ge N; linarith
  have h1 : (0:ℝ) < 1 + blockScale N := by linarith
  have h2 : (0:ℝ) < (N:ℝ) + 62 := by positivity
  unfold famJe
  rw [Fin.sum_univ_three, jac_20, jac_21, jac_22]
  have e2 : famx N 2 - famSolvedCharge N 2 = blockScale N / 2 := by
      simp only [famx_two, famSolvedCharge]; ring
  rw [e2]
  field_simp
  ring

/-- At the root, `Je` dominates half the scale — the branch selector for the potential. -/
lemma famJe_root_ge (N : ℕ) : blockScale N / 2 ≤ famJe N 0 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + blockScale N := by linarith
  rw [famJe_root, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (blockScale N)]

/-- At the block rule `1`, `Je` dominates half the scale. -/
lemma famJe_slow_ge (N : ℕ) : blockScale N / 2 ≤ famJe N 1 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have h1 : (0:ℝ) < 1 + blockScale N := by linarith
  have h2 : (0:ℝ) < (N:ℝ) + 62 := by positivity
  rw [famJe_slow, le_div_iff₀ (by positivity), hb]
  nlinarith [hn, pow_nonneg hn 2, pow_nonneg hn 3, pow_nonneg hn 4,
    mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]

/-- At the block rule `2`, `Je` is dominated by half the scale. -/
lemma famJe_fast_le (N : ℕ) : famJe N 2 ≤ blockScale N / 2 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have h1 : (0:ℝ) < 1 + blockScale N := by linarith
  have h2 : (0:ℝ) < (N:ℝ) + 62 := by positivity
  rw [famJe_fast, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (blockScale N), mul_nonneg hn (sq_nonneg (blockScale N))]

/-- The coinductive potential at the root, on the capped branch. -/
lemma famPsi_root (N : ℕ) : famPsi N 0 = 7/20 * blockScale N := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hJ := famJe_root_ge N
  unfold famPsi
  have e0 : famx N 0 - famSolvedCharge N 0 - 1 * famSolvedCharge N 0 / 2 = 7/20
      * blockScale N := by
    simp only [famx_zero, famSolvedCharge]; ring
  have e0' : famx N 0 - famSolvedCharge N 0 - famJe N 0 = 17/20 * blockScale N - famJe N 0 := by
    simp only [famx_zero, famSolvedCharge]; ring
  rw [e0, e0', max_eq_left, ]
  rw [max_le_iff]
  constructor
  · linarith
  · linarith

/-- The coinductive potential at the block rule `1`, on the capped branch. -/
lemma famPsi_slow (N : ℕ) : famPsi N 1 = blockScale N / 2 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hJ := famJe_slow_ge N
  unfold famPsi
  have e1 : famx N 1 - famSolvedCharge N 1 - 1 * famSolvedCharge N 1 / 2
      = blockScale N / 2 := by
    simp only [famx_one, famSolvedCharge]; ring
  have e1' : famx N 1 - famSolvedCharge N 1 - famJe N 1 = blockScale N - famJe N 1 := by
    simp only [famx_one, famSolvedCharge]; ring
  rw [e1, e1', max_eq_left]
  rw [max_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- The coinductive potential at the block rule `2`, on the Jacobian branch. -/
lemma famPsi_fast (N : ℕ) : famPsi N 2 = blockScale N / 2 - famJe N 2 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hJ := famJe_fast_le N
  unfold famPsi
  have e2 : famx N 2 - famSolvedCharge N 2 - 1 * famSolvedCharge N 2 / 2 = 0 := by
    simp only [famx_two, famSolvedCharge]; ring
  have e2' : famx N 2 - famSolvedCharge N 2 - famJe N 2 = blockScale N / 2 - famJe N 2 := by
    simp only [famx_two, famSolvedCharge]; ring
  rw [e2, e2', max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith)]

/-! ### The three `A_q` rows -/

/-- `A_q[Z, Y₁]`. -/
noncomputable def bA (N : ℕ) : ℝ :=
  1001 * (700 * ((famGraph N).Φ (famx N) 0 / (1001 * (1 + 2*blockScale N)))^2)

/-- `A_q[Z, Y₂]`. -/
noncomputable def bB (N : ℕ) : ℝ :=
  1001 * (300 * ((famGraph N).Φ (famx N) 0 / (1001 * (1 + 3/2*blockScale N)))^2)

/-- `A_q[Y₁, Y₁]`. -/
noncomputable def cA (N : ℕ) : ℝ :=
  ((N:ℝ)+62) * (((N:ℝ)+61)
    * ((famGraph N).Φ (famx N) 1 / (((N:ℝ)+62) * (1 + 2*blockScale N)))^2)

/-- `A_q[Y₂, Y₂]`. -/
noncomputable def cB (N : ℕ) : ℝ :=
  ((N:ℝ)+62) * (((N:ℝ)+61)
    * ((famGraph N).Φ (famx N) 2 / (((N:ℝ)+62) * (1 + 3/2*blockScale N)))^2)

/-- The `A_q`-action at the root: the row `(0, b₁, b₂)` — the root has no self-edge. -/
lemma aqApply_root (N : ℕ) (v : Fin 3 → ℝ) :
    (famGraph N).aqApply (famx N) v 0 = bA N * v 1 + bB N * v 2 := by
  change (((famGraph N).n 0 : ℕ) : ℝ) * ∑ p : Fin 1001,
      ((famGraph N).hq (R := 0) (famx N) p)^2
        * ∑ S, (((famGraph N).mult 0 p S : ℕ) : ℝ) * v S = _
  rw [n_root]
  have h := sum_root
    (((famGraph N).Φ (famx N) 0 / (1001 * (1 + 2*blockScale N)))^2 * v 1)
    (((famGraph N).Φ (famx N) 0 / (1001 * (1 + 3/2*blockScale N)))^2 * v 2)
    0
    (fun p : Fin 1001 => ((famGraph N).hq (R := 0) (famx N) p)^2
      * ∑ S, (((famGraph N).mult 0 p S : ℕ) : ℝ) * v S)
    (fun p => by
      have hq_val : (famGraph N).hq (R := 0) (famx N) p
          = (famGraph N).Φ (famx N) 0
              / (1001 * (famGraph N).stepProdCharge (R := 0) (famx N) p) := by
        change (famGraph N).Φ (famx N) 0 / ((((famGraph N).n 0 : ℕ) : ℝ)
            * (famGraph N).stepProdCharge (R := 0) (famx N) p) = _
        rw [n_root]; norm_num
      rw [hq_val, wx_root N p, Fin.sum_univ_three]
      rcases lt_or_ge (p : ℕ) 700 with h1 | h1
      · have _h2 : (p : ℕ) < 1000 := by omega
        simp [famGraph, h1]
      · rcases lt_or_ge (p : ℕ) 1000 with h2 | h2
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          simp [famGraph, h1', h2]
        · have h1' : ¬ (p : ℕ) < 700 := by omega
          have h2' : ¬ (p : ℕ) < 1000 := by omega
          simp [famGraph, h1', h2'])
  rw [h, bA, bB]
  push_cast
  ring

/-- The `A_q`-action at the block rule `1`: the row `(0, c₁, 0)`. -/
lemma aqApply_slow (N : ℕ) (v : Fin 3 → ℝ) :
    (famGraph N).aqApply (famx N) v 1 = cA N * v 1 := by
  change (((famGraph N).n 1 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      ((famGraph N).hq (R := 1) (famx N) p)^2
        * ∑ S, (((famGraph N).mult 1 p S : ℕ) : ℝ) * v S = _
  rw [n_slow]
  have h := sum_block (N + 61)
    (((famGraph N).Φ (famx N) 1 / (((N:ℝ)+62) * (1 + 2*blockScale N)))^2 * v 1) 0
    (fun p : Fin (N + 61 + 1) => ((famGraph N).hq (R := 1) (famx N) p)^2
      * ∑ S, (((famGraph N).mult 1 p S : ℕ) : ℝ) * v S)
    (fun p => by
      have hq_val : (famGraph N).hq (R := 1) (famx N) p
          = (famGraph N).Φ (famx N) 1
              / (((N:ℝ)+62) * (famGraph N).stepProdCharge (R := 1) (famx N) p) := by
        change (famGraph N).Φ (famx N) 1 / ((((famGraph N).n 1 : ℕ) : ℝ)
            * (famGraph N).stepProdCharge (R := 1) (famx N) p) = _
        rw [n_slow]; push_cast; ring_nf
      rw [hq_val, wx_slow N p, Fin.sum_univ_three]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h, cA]
  push_cast
  ring

/-- The `A_q`-action at the block rule `2`: the row `(0, 0, c₂)`. -/
lemma aqApply_fast (N : ℕ) (v : Fin 3 → ℝ) :
    (famGraph N).aqApply (famx N) v 2 = cB N * v 2 := by
  change (((famGraph N).n 2 : ℕ) : ℝ) * ∑ p : Fin (N + 61 + 1),
      ((famGraph N).hq (R := 2) (famx N) p)^2
        * ∑ S, (((famGraph N).mult 2 p S : ℕ) : ℝ) * v S = _
  rw [n_fast]
  have h := sum_block (N + 61)
    (((famGraph N).Φ (famx N) 2 / (((N:ℝ)+62) * (1 + 3/2*blockScale N)))^2 * v 2) 0
    (fun p : Fin (N + 61 + 1) => ((famGraph N).hq (R := 2) (famx N) p)^2
      * ∑ S, (((famGraph N).mult 2 p S : ℕ) : ℝ) * v S)
    (fun p => by
      have hq_val : (famGraph N).hq (R := 2) (famx N) p
          = (famGraph N).Φ (famx N) 2
              / (((N:ℝ)+62) * (famGraph N).stepProdCharge (R := 2) (famx N) p) := by
        change (famGraph N).Φ (famx N) 2 / ((((famGraph N).n 2 : ℕ) : ℝ)
            * (famGraph N).stepProdCharge (R := 2) (famx N) p) = _
        rw [n_fast]; push_cast; ring_nf
      rw [hq_val, wx_fast N p, Fin.sum_univ_three]
      rcases lt_or_ge (p : ℕ) (N + 61) with h1 | h1
      · simp [famGraph, h1]
      · have h1' : ¬ (p : ℕ) < N + 61 := by omega
        simp [famGraph, h1'])
  rw [h, cB]
  push_cast
  ring

/-! ### The iterated action -/

lemma aqIter_slow (N : ℕ) (v : Fin 3 → ℝ) (k : ℕ) :
    (famGraph N).aqIter (famx N) v k 1 = (cA N)^k * v 1 := by
  induction k with
  | zero => simp [Skeleton.aqIter]
  | succ k ih =>
      change (famGraph N).aqApply (famx N) ((famGraph N).aqIter (famx N) v k) 1 = _
      rw [aqApply_slow, ih]; ring

/-- The iterated action at the block rule `2`: a pure self-loop, so a power of `c₂`. -/
lemma aqIter_fast (N : ℕ) (v : Fin 3 → ℝ) (k : ℕ) :
    (famGraph N).aqIter (famx N) v k 2 = (cB N)^k * v 2 := by
  induction k with
  | zero => simp [Skeleton.aqIter]
  | succ k ih =>
      change (famGraph N).aqApply (famx N) ((famGraph N).aqIter (famx N) v k) 2 = _
      rw [aqApply_fast, ih]; ring

/-- The closed form of the iterated `A_q`-action at the root: the root has no self-edge,
so every iterate beyond the first is carried entirely by the two self-loop children. -/
lemma aqIter_root_succ (N : ℕ) (v : Fin 3 → ℝ) (k : ℕ) :
    (famGraph N).aqIter (famx N) v (k + 1) 0
      = bA N * ((cA N)^k * v 1) + bB N * ((cB N)^k * v 2) := by
  change (famGraph N).aqApply (famx N) ((famGraph N).aqIter (famx N) v k) 0 = _
  rw [aqApply_root, aqIter_slow, aqIter_fast]

/-! ### The escape-scaled block constants -/

/-- `s₁ = (1 + x(Y₁))·(escape reciprocal charge)` at a block rule. -/
noncomputable def sA (N : ℕ) : ℝ := (1 + 2*blockScale N) * invEscBlock N

/-- `s₂ = (1 + x(Y₂))·(escape reciprocal charge)` at a block rule. -/
noncomputable def sB (N : ℕ) : ℝ := (1 + 3/2*blockScale N) * invEscBlock N

/-- The escape-scaled constant at the block rule `1` is below `2003/1000`. -/
lemma sA_lt (N : ℕ) : sA N < 2003/1000 := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  rw [sA, invEscBlock_eq, hb]
  rw [← mul_div_assoc, div_lt_iff₀ (by nlinarith)]
  nlinarith [hn, pow_nonneg hn 2, mul_nonneg hn hn]

/-- The escape-scaled constant at the block rule `1` is above `2002/1000`. -/
lemma sA_gt (N : ℕ) : 2002/1000 < sA N := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  rw [sA, invEscBlock_eq, hb]
  rw [← mul_div_assoc, lt_div_iff₀ (by nlinarith)]
  nlinarith [hn, pow_nonneg hn 2, mul_nonneg hn hn]

/-- The escape-scaled constant at the block rule `2` is below `1503/1000`. -/
lemma sB_lt (N : ℕ) : sB N < 1503/1000 := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  rw [sB, invEscBlock_eq, hb]
  rw [← mul_div_assoc, div_lt_iff₀ (by nlinarith)]
  nlinarith [hn, pow_nonneg hn 2, mul_nonneg hn hn]

/-- The escape-scaled constant at the block rule `2` is above `3003/2000`. -/
lemma sB_gt (N : ℕ) : 3003/2000 < sB N := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  rw [sB, invEscBlock_eq, hb]
  rw [← mul_div_assoc, lt_div_iff₀ (by nlinarith)]
  nlinarith [hn, pow_nonneg hn 2, mul_nonneg hn hn]

/-! ### Closed forms at the two block rules -/

lemma pA_pos (N : ℕ) : 0 < ((N:ℝ)+61) + sA N := by
  have := sA_gt N; have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N; linarith

/-- The escape-scaled block size at the rule `2` is positive. -/
lemma pB_pos (N : ℕ) : 0 < ((N:ℝ)+61) + sB N := by
  have := sB_gt N; have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N; linarith

/-- The reciprocal-value sum at the block rule `1`, in escape-scaled form. -/
lemma sxSlow_eq (N : ℕ) :
    sxSlow N = (((N:ℝ)+61) + sA N)/(1 + 2*blockScale N) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  rw [sxSlow, sA]
  field_simp

/-- The reciprocal-value sum at the block rule `2`, in escape-scaled form. -/
lemma sxFast_eq (N : ℕ) :
    sxFast N = (((N:ℝ)+61) + sB N)/(1 + 3/2*blockScale N) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  rw [sxFast, sB]
  field_simp

/-- Escape-scaled closed form of `Φ(x)` at the block rule `1`. -/
lemma Phix_slow_eq (N : ℕ) : (famGraph N).Φ (famx N) 1
    = ((N:ℝ)+62)*(1 + 2*blockScale N)/(((N:ℝ)+61) + sA N) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  have h2 := pA_pos N
  rw [Phix_slow, sxSlow_eq, div_div_eq_mul_div, mul_comm]

/-- Escape-scaled closed form of `Φ(x)` at the block rule `2`. -/
lemma Phix_fast_eq (N : ℕ) : (famGraph N).Φ (famx N) 2
    = ((N:ℝ)+62)*(1 + 3/2*blockScale N)/(((N:ℝ)+61) + sB N) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  have h2 := pB_pos N
  rw [Phix_fast, sxFast_eq, div_div_eq_mul_div, mul_comm]

/-- Escape-scaled closed form of the self-loop constant at the block rule `1`. -/
lemma cA_eq (N : ℕ) :
    cA N = ((N:ℝ)+61)*((N:ℝ)+62)/(((N:ℝ)+61) + sA N)^2 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  have h2 := pA_pos N
  have h3 : (0:ℝ) < (N:ℝ) + 62 := by positivity
  rw [cA, Phix_slow_eq]
  field_simp

/-- Escape-scaled closed form of the self-loop constant at the block rule `2`. -/
lemma cB_eq (N : ℕ) :
    cB N = ((N:ℝ)+61)*((N:ℝ)+62)/(((N:ℝ)+61) + sB N)^2 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  have h2 := pB_pos N
  have h3 : (0:ℝ) < (N:ℝ) + 62 := by positivity
  rw [cB, Phix_fast_eq]
  field_simp

/-- Escape-scaled closed form of the residual at the block rule `1`. -/
lemma famr_slow_eq (N : ℕ) : famr N 1
    = (2000*((N:ℝ)+61)*sA N - 2001*((N:ℝ)+61) - 1)/(((N:ℝ)+61) + sA N) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have h2 := pA_pos N
  rw [famr, Phix_slow_eq, famx_one, hb]
  field_simp
  ring

/-- Escape-scaled closed form of the residual at the block rule `2`. -/
lemma famr_fast_eq (N : ℕ) : famr N 2
    = (1500*((N:ℝ)+61)*sB N - 1501*((N:ℝ)+61) - 1)/(((N:ℝ)+61) + sB N) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have h2 := pB_pos N
  rw [famr, Phix_fast_eq, famx_two, hb]
  field_simp
  ring

/-! ### Bounds on the block constants and defects -/

lemma cA_nonneg (N : ℕ) : 0 ≤ cA N := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  rw [cA_eq]; positivity

/-- The self-loop constant at the block rule `2` is nonnegative. -/
lemma cB_nonneg (N : ℕ) : 0 ≤ cB N := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  rw [cB_eq]; positivity

/-- The self-loop constant at the block rule `1` is at most `1`. -/
lemma cA_le_one (N : ℕ) : cA N ≤ 1 := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hs := sA_gt N
  have hp := pA_pos N
  rw [cA_eq, div_le_one (by positivity)]
  nlinarith [sq_nonneg (sA N), mul_nonneg hn hn]

/-- The self-loop constant at the block rule `2` is at most `1`. -/
lemma cB_le_one (N : ℕ) : cB N ≤ 1 := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hs := sB_gt N
  have hp := pB_pos N
  rw [cB_eq, div_le_one (by positivity)]
  nlinarith [sq_nonneg (sB N), mul_nonneg hn hn]

/-- The potential at the block rule `2` is nonnegative. -/
lemma famPsi_fast_nonneg (N : ℕ) : 0 ≤ famPsi N 2 := by
  have := famJe_fast_le N
  rw [famPsi_fast]; linarith

/-- The potential at the block rule `2` is bounded uniformly in the block size. -/
lemma famPsi_fast_le (N : ℕ) : famPsi N 2 ≤ 510 := by
  have hn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + blockScale N := by linarith
  have h2 : (0:ℝ) < (N:ℝ) + 62 := by positivity
  have key : 1000*((N:ℝ)+61)/2 - 510
      ≤ ((N:ℝ)+61)*(1000*((N:ℝ)+61))^3/(2*((N:ℝ)+62)*(1+1000*((N:ℝ)+61))^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hn, pow_nonneg hn 2, pow_nonneg hn 3, pow_nonneg hn 4,
      mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
  rw [famPsi_fast, famJe_fast, hb]
  linarith

/-- The depth-one defect at the block rule `1`. -/
noncomputable def defA (N : ℕ) : ℝ := famPsi N 1 * (1 - cA N) - famr N 1

/-- The depth-one defect at the block rule `2`. -/
noncomputable def defB (N : ℕ) : ℝ := famPsi N 2 * (1 - cB N) - famr N 2

/-- The depth-one defect at the block rule `1`, cleared of its denominator. -/
lemma defA_num (N : ℕ) : defA N * (((N:ℝ)+61) + sA N)^2
    = 500*((N:ℝ)+61)*((((N:ℝ)+61) + sA N)^2 - ((N:ℝ)+61)*((N:ℝ)+62))
      - (2000*((N:ℝ)+61)*sA N - 2001*((N:ℝ)+61) - 1)*(((N:ℝ)+61) + sA N) := by
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  have hp := pA_pos N
  rw [defA, famPsi_slow, cA_eq, famr_slow_eq, hb]
  field_simp
  ring

/-- The depth-one defect at the block rule `2`, cleared of its denominator. -/
lemma defB_num (N : ℕ) : defB N * (((N:ℝ)+61) + sB N)^2
    = famPsi N 2 * ((((N:ℝ)+61) + sB N)^2 - ((N:ℝ)+61)*((N:ℝ)+62))
      - (1500*((N:ℝ)+61)*sB N - 1501*((N:ℝ)+61) - 1)*(((N:ℝ)+61) + sB N) := by
  have hp := pB_pos N
  rw [defB, cB_eq, famr_fast_eq]
  field_simp

/-- The depth-one defect at the block rule `1` is nonpositive. -/
lemma defA_nonpos (N : ℕ) : defA N ≤ 0 := by
  have hn : (61:ℝ) ≤ (N:ℝ) + 61 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hs1 := sA_gt N
  have hs2 := sA_lt N
  have hp := pA_pos N
  have hnum := defA_num N
  nlinarith [hnum, sq_nonneg (((N:ℝ)+61) + sA N), mul_pos hp hp,
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ sA N - 2002/1000),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ 2003/1000 - sA N),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61) (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61)]

/-- The depth-one defect at the block rule `1` is at least `−550`, uniformly in the block size. -/
lemma defA_ge (N : ℕ) : -550 ≤ defA N := by
  have hn : (61:ℝ) ≤ (N:ℝ) + 61 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hs1 := sA_gt N
  have hs2 := sA_lt N
  have hp := pA_pos N
  have hnum := defA_num N
  nlinarith [hnum, mul_pos hp hp,
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ sA N - 2002/1000),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ 2003/1000 - sA N),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61) (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61)]

/-- The depth-one defect at the block rule `2` is nonpositive. -/
lemma defB_nonpos (N : ℕ) : defB N ≤ 0 := by
  have hn : (61:ℝ) ≤ (N:ℝ) + 61 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hs1 := sB_gt N
  have hs2 := sB_lt N
  have hp := pB_pos N
  have hq0 := famPsi_fast_nonneg N
  have hq1 := famPsi_fast_le N
  have hnum := defB_num N
  nlinarith [hnum, mul_pos hp hp,
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ sB N - 3003/2000),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ 1503/1000 - sB N),
    mul_nonneg hq0 (by linarith : (0:ℝ) ≤ 1503/1000 - sB N),
    mul_nonneg (by linarith : (0:ℝ) ≤ 510 - famPsi N 2) (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61) (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61)]

/-- The depth-one defect at the block rule `2` is at least `−800`, uniformly in the block size. -/
lemma defB_ge (N : ℕ) : -800 ≤ defB N := by
  have hn : (61:ℝ) ≤ (N:ℝ) + 61 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hs1 := sB_gt N
  have hs2 := sB_lt N
  have hp := pB_pos N
  have hq0 := famPsi_fast_nonneg N
  have hq1 := famPsi_fast_le N
  have hnum := defB_num N
  nlinarith [hnum, mul_pos hp hp,
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ sB N - 3003/2000),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)) (by linarith : (0:ℝ) ≤ 1503/1000 - sB N),
    mul_nonneg hq0 (by linarith : (0:ℝ) ≤ sB N - 3003/2000),
    mul_nonneg hq0 (by linarith : (0:ℝ) ≤ ((N:ℝ)+61)),
    mul_nonneg (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61) (by linarith : (0:ℝ) ≤ ((N:ℝ)+61) - 61)]

/-! ### Bounds at the root -/

lemma sxRoot_id (N : ℕ) :
    blockScale N / 1000 * sxRoot N
      = 551/1000 - (7/20)/(1 + 2*blockScale N) - (1/5)/(1 + 3/2*blockScale N)
        + 1/(blockScale N + 1) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  have h2 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  have h3 : (0:ℝ) < blockScale N := by linarith
  have h4 : (0:ℝ) < blockScale N + 1 := by linarith
  rw [sxRoot, invEscRoot_eq]
  field_simp
  ring

/-- The reciprocal-value sum at the root is positive. -/
lemma sxRoot_pos (N : ℕ) : 0 < sxRoot N := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  have h2 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  have h3 := invEscRoot_pos N
  rw [sxRoot]
  have : (0:ℝ) < 700/(1 + 2*blockScale N) := by positivity
  have : (0:ℝ) < 300/(1 + 3/2*blockScale N) := by positivity
  linarith

/-- A lower bound on the scaled reciprocal-value sum at the root. -/
lemma sxRoot_lo (N : ℕ) : 551 ≤ blockScale N * sxRoot N := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  have h2 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  have h4 : (0:ℝ) < blockScale N + 1 := by linarith
  have key : (7/20)/(1 + 2*blockScale N) + (1/5)/(1 + 3/2*blockScale N)
      ≤ 1/(blockScale N + 1) := by
    rw [div_add_div _ _ (ne_of_gt h1) (ne_of_gt h2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (blockScale N)]
  have hid := sxRoot_id N
  have hmul : blockScale N * sxRoot N = 1000 * (blockScale N / 1000 * sxRoot N) := by ring
  rw [hmul, hid]
  linarith

/-- An upper bound on the scaled reciprocal-value sum at the root. -/
lemma sxRoot_hi (N : ℕ) : blockScale N * sxRoot N ≤ 551 + 1000/blockScale N := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  have h2 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  have h3 : (0:ℝ) < blockScale N := by linarith
  have h4 : (0:ℝ) < blockScale N + 1 := by linarith
  have k1 : (0:ℝ) ≤ (7/20)/(1 + 2*blockScale N) := by positivity
  have k2 : (0:ℝ) ≤ (1/5)/(1 + 3/2*blockScale N) := by positivity
  have k3 : 1/(blockScale N + 1) ≤ 1/blockScale N :=
    one_div_le_one_div_of_le h3 (by linarith)
  have hid := sxRoot_id N
  have hmul : blockScale N * sxRoot N = 1000 * (blockScale N / 1000 * sxRoot N) := by ring
  rw [hmul, hid]
  have : (1000:ℝ) * (1/blockScale N) = 1000/blockScale N := by ring
  linarith

/-- `Φ(x)` is positive at the root. -/
lemma Phix_root_pos (N : ℕ) : 0 < (famGraph N).Φ (famx N) 0 := by
  rw [Phix_root]; exact div_pos (by norm_num) (sxRoot_pos N)

/-- An upper bound on `Φ(x)` at the root, uniform in the block size. -/
lemma Phix_root_ub (N : ℕ) :
    (famGraph N).Φ (famx N) 0 ≤ 18167/10000 * blockScale N := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hs := sxRoot_pos N
  have hlo := sxRoot_lo N
  rw [Phix_root, div_le_iff₀ hs]
  nlinarith [hlo, hs, hV]

/-- A lower bound on `Φ(x)` at the root, uniform in the block size. -/
lemma Phix_root_lb (N : ℕ) :
    9083/5000 * blockScale N ≤ (famGraph N).Φ (famx N) 0 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hs := sxRoot_pos N
  have hhi := sxRoot_hi N
  have h3 : (0:ℝ) < blockScale N := by linarith
  have hkey : blockScale N * (blockScale N * sxRoot N) ≤ 551 * blockScale N + 1000 := by
    have := mul_le_mul_of_nonneg_left hhi (le_of_lt h3)
    calc blockScale N * (blockScale N * sxRoot N)
        ≤ blockScale N * (551 + 1000/blockScale N) := this
      _ = 551 * blockScale N + 1000 := by field_simp
  rw [Phix_root, le_div_iff₀ hs]
  nlinarith [hkey, hs, hV]

/-- The residual at the root is a bounded fraction of the scale. -/
lemma famr_root_le (N : ℕ) : famr N 0 ≤ 167/5000 * blockScale N := by
  have h := Phix_root_lb N
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  rw [famr, famx_zero]
  linarith

/-- Closed form of the first root entry of the action. -/
lemma bA_eq (N : ℕ) :
    bA N = 700 * ((famGraph N).Φ (famx N) 0)^2 / (1001 * (1 + 2*blockScale N)^2) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  rw [bA]
  field_simp

/-- Closed form of the second root entry of the action. -/
lemma bB_eq (N : ℕ) :
    bB N = 300 * ((famGraph N).Φ (famx N) 0)^2 / (1001 * (1 + 3/2*blockScale N)^2) := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h2 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  rw [bB]
  field_simp

/-- The first root entry of the action is nonnegative. -/
lemma bA_nonneg (N : ℕ) : 0 ≤ bA N := by
  rw [bA]
  have h := sq_nonneg ((famGraph N).Φ (famx N) 0 / (1001 * (1 + 2*blockScale N)))
  linarith

/-- The second root entry of the action is nonnegative. -/
lemma bB_nonneg (N : ℕ) : 0 ≤ bB N := by
  rw [bB]
  have h := sq_nonneg ((famGraph N).Φ (famx N) 0 / (1001 * (1 + 3/2*blockScale N)))
  linarith

/-- The first root entry of the action is bounded uniformly in the block size. -/
lemma bA_le (N : ℕ) : bA N ≤ 578/1000 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h1 : (0:ℝ) < 1 + 2*blockScale N := by linarith
  have hp := Phix_root_pos N
  have hu := Phix_root_ub N
  rw [bA_eq, div_le_iff₀ (by positivity)]
  nlinarith [hu, hp, hV, sq_nonneg (blockScale N)]

/-- The second root entry of the action is bounded uniformly in the block size. -/
lemma bB_le (N : ℕ) : bB N ≤ 45/100 := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have h2 : (0:ℝ) < 1 + 3/2*blockScale N := by linarith
  have hp := Phix_root_pos N
  have hu := Phix_root_ub N
  rw [bB_eq, div_le_iff₀ (by positivity)]
  nlinarith [hu, hp, hV, sq_nonneg (blockScale N)]

/-- The depth-one defect at the root. -/
noncomputable def defZ (N : ℕ) : ℝ :=
  famPsi N 0 - famr N 0 - bA N * famPsi N 1 - bB N * famPsi N 2

/-- The depth-one defect at the root is at least `V/45`, `V` the common scale, so it grows at least
linearly in the block size. -/
lemma defZ_ge (N : ℕ) : blockScale N / 45 ≤ defZ N := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hr := famr_root_le N
  have hbA := bA_le N
  have hbA0 := bA_nonneg N
  have hbB := bB_le N
  have hbB0 := bB_nonneg N
  have hq0 := famPsi_fast_nonneg N
  have hq1 := famPsi_fast_le N
  have h1 : bA N * famPsi N 1 ≤ 578/1000 * (blockScale N / 2) := by
    rw [famPsi_slow]
    exact mul_le_mul_of_nonneg_right hbA (by linarith)
  have h2 : bB N * famPsi N 2 ≤ 45/100 * 510 :=
    mul_le_mul hbB hq1 hq0 (by norm_num)
  rw [defZ, famPsi_root]
  linarith

/-! ### Admissibility of the member for the one-bit hypotheses -/

/-- `x` is a **strict** supersolution: `Φ(x) < x` at every rule. -/
theorem Phi_famx_lt (N : ℕ) : ∀ R, (famGraph N).Φ (famx N) R < famx N R := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  have hn : (61:ℝ) ≤ (N:ℝ) + 61 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
  intro R
  fin_cases R
  · change (famGraph N).Φ (famx N) 0 < famx N 0
    have := Phix_root_ub N
    rw [famx_zero]
    linarith
  · change (famGraph N).Φ (famx N) 1 < famx N 1
    have hp := pA_pos N
    have hs := sA_gt N
    rw [famx_one, Phix_slow_eq, div_lt_iff₀ hp, hb]
    nlinarith [hs, hn, hp]
  · change (famGraph N).Φ (famx N) 2 < famx N 2
    have hp := pB_pos N
    have hs := sB_gt N
    rw [famx_two, Phix_fast_eq, div_lt_iff₀ hp, hb]
    nlinarith [hs, hn, hp]

/-- The fixed point lies below the supersolution, `Γ̄ ≤ x`. -/
theorem famSolvedCharge_le_famx (N : ℕ) : ∀ R, famSolvedCharge N R ≤ famx N R := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  intro R
  fin_cases R
  · change blockScale N ≤ 37/20 * blockScale N; linarith
  · change blockScale N ≤ 2 * blockScale N; linarith
  · change blockScale N ≤ 3/2 * blockScale N; linarith

/-- The relative error is inside the cap: `x − Γ̄ ≤ ξ^rel_∞·Γ̄` with `ξ^rel_∞ = 1`. -/
theorem sub_famSolvedCharge_le_one_mul (N : ℕ) : ∀ R,
    famx N R - famSolvedCharge N R ≤ 1 * famSolvedCharge N R := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  intro R
  fin_cases R
  · change 37/20 * blockScale N - blockScale N ≤ 1 * blockScale N; linarith
  · change 2 * blockScale N - blockScale N ≤ 1 * blockScale N; linarith
  · change 3/2 * blockScale N - blockScale N ≤ 1 * blockScale N; linarith

/-- `Γ̄` is positive. -/
theorem famSolvedCharge_pos (N : ℕ) : ∀ R, 0 < famSolvedCharge N R := by
  have hV : (61000:ℝ) ≤ blockScale N := blockScale_ge N
  intro R
  fin_cases R <;> · change 0 < blockScale N; linarith

/-! ### The truncated geometric sums -/

/-- The truncated geometric sum at the block rule `1` is at most its length. -/
lemma geomA_le (N M : ℕ) : ∑ i ∈ Finset.range M, (cA N)^i ≤ (M : ℝ) := by
  have h := Finset.sum_le_card_nsmul (Finset.range M) (fun i => (cA N)^i) 1
    (fun i _ => pow_le_one₀ (cA_nonneg N) (cA_le_one N))
  simpa using h

/-- The truncated geometric sum at the block rule `2` is at most its length. -/
lemma geomB_le (N M : ℕ) : ∑ i ∈ Finset.range M, (cB N)^i ≤ (M : ℝ) := by
  have h := Finset.sum_le_card_nsmul (Finset.range M) (fun i => (cB N)^i) 1
    (fun i _ => pow_le_one₀ (cB_nonneg N) (cB_le_one N))
  simpa using h

/-- The telescoping identity for the truncated geometric sum at the block rule `1`. -/
lemma geomA_mul (N M : ℕ) :
    (1 - cA N) * (∑ i ∈ Finset.range M, (cA N)^i) = 1 - (cA N)^M := by
  have h := geom_sum_mul (cA N) M
  nlinarith [h]

/-- The telescoping identity for the truncated geometric sum at the block rule `2`. -/
lemma geomB_mul (N M : ℕ) :
    (1 - cB N) * (∑ i ∈ Finset.range M, (cB N)^i) = 1 - (cB N)^M := by
  have h := geom_sum_mul (cB N) M
  nlinarith [h]

/-! ### The weighted block defects -/

/-- The weighted defect at the block rule `1` is bounded below. -/
lemma bA_defA_ge (N : ℕ) : -(3179/10 : ℝ) ≤ bA N * defA N := by
  have h1 := bA_le N
  have h2 := bA_nonneg N
  have h3 := defA_nonpos N
  have h4 := defA_ge N
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 578/1000 - bA N)
    (by linarith : (0:ℝ) ≤ -defA N)]

/-- The weighted defect at the block rule `2` is bounded below. -/
lemma bB_defB_ge (N : ℕ) : -(360 : ℝ) ≤ bB N * defB N := by
  have h1 := bB_le N
  have h2 := bB_nonneg N
  have h3 := defB_nonpos N
  have h4 := defB_ge N
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 45/100 - bB N)
    (by linarith : (0:ℝ) ≤ -defB N)]

end ClusterFamilyWitness

end PricedGrammars
