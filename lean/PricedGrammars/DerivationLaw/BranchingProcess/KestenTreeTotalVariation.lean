/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar

/-!
# Kesten's limit on a grammar, with the total-variation series summable

On a skeleton with a proper law `Q` whose mean matrix `M_Q` is irreducible and critical, with a
production of positive probability that has two references, and with `v > 0` the right fixed vector
of `M_Q`, the series over the census vectors `j : V → ℕ`

    `Σ_j |Q_R(gen_k = j | a node at depth n) − ⟨j, v⟩ Q_R(gen_k = j) / v_R|`

is summable at every depth `n`, so Kesten's limit in total variation
(`PricedGrammars.Skeleton.tendsto_cond_derivCensus_eq_critical`) is the limit of a convergent
series and not the value `0` a real `tsum` takes on a divergent family. The summability needs less:
that every derivation finishes, and a vector `v ≥ 0` fixed by `M_Q`, which may be reducible.

## Main results

* `PricedGrammars.Skeleton.summable_abs_cond_derivCensus_sub` — where the finite derivations have
  total mass one from every rule, at a vector `v ≥ 0` with `M_Q v = v`: the total-variation series
  is summable at every `k` and `n`.
* `PricedGrammars.Skeleton.tendsto_cond_derivCensus_eq_critical_and_summable` — under the hypotheses
  of `PricedGrammars.Skeleton.tendsto_cond_derivCensus_eq_critical` (`M_Q` irreducible,
  positive `u`, `v` at eigenvalue one with `⟨u, v⟩ = 1`, a production of positive probability with
  two references): the pointwise limit, and the total-variation series summable at every `n` with
  sum tending to `0`.

## Modeling decisions

* The conditional mass and the limit are written as in
  `PricedGrammars.Skeleton.tendsto_cond_derivCensus_eq_critical`: ratios of masses of derivations
  in `ℝ`, the census at depth `k` a vector `V → ℕ`.
* Summability holds at every `n`, including `n < k`: the masses with a node at depth `n`, split by
  the census, add up to at most one, and the size-biased masses add up to `v_R`.

## Scope

* Only summability is proved here; the limits are those of
  `PricedGrammars.Skeleton.tendsto_cond_derivCensus_eq_critical`, under its hypotheses.

## Tags

Kesten's tree, total variation, critical grammar, census, summability
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix
open MeasureTheory Filter Topology

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The total-variation series converges at every depth**: where the finite derivations have total
mass one from every rule, at a vector `v ≥ 0` with `M_Q v = v`, the family `j ↦ |Q_R(gen_k = j | a
node at depth n) − ⟨j, v⟩ Q_R(gen_k = j) / v_R|` is summable at every `k` and `n`: the masses with a
node at depth `n`, split by the census, add up to at most one, and the size-biased masses add up to
`v_R`. Here `Q` is proper. -/
theorem summable_abs_cond_derivCensus_sub {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {v : V → ℝ} (hv : ∀ S, 0 ≤ v S)
    (hvm : G.meanMatrix Q *ᵥ v = v) (R : V) (k n : ℕ) :
    Summable fun j : V → ℕ => |(∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
          DerivationLaw.derivCensus τ k = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
            else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal -
      ((fun S => (j S : ℝ)) ⬝ᵥ v) *
        (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / v R| := by
  -- the masses with a node at depth `n`, split by the census, add up to at most one
  have hsplit : ∑' j : V → ℕ, (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
      DerivationLaw.derivCensus τ k = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) =
      ∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0 := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    by_cases hτ : n < DerivationLaw.height τ
    · rw [tsum_eq_single (DerivationLaw.derivCensus τ k) fun j hj => if_neg fun h' =>
        hj h'.2.symm, if_pos ⟨hτ, rfl⟩, if_pos hτ]
    · simp [hτ]
  have hle : (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) ≤ 1 := by
    calc _ ≤ ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ :=
          ENNReal.tsum_le_tsum fun τ => by split_ifs <;> simp
      _ = 1 := hcons R
  refine summable_abs_iff.2 (Summable.sub (Summable.div_const (ENNReal.summable_toReal ?_) _)
    -- the size-biased masses add up to `v R`
    ((hasSum_dotProduct_mul_tsum_ite_derivCensus hQ hcons v hv hvm R k).summable.div_const (v R)))
  rw [hsplit]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

/-- **Kesten's limit on a grammar, with a summable total-variation series**: at a proper law with
irreducible critical mean matrix `M_Q` (strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`,
`u ⬝ᵥ v = 1`) and a production of positive probability with at least two references, from `R`, given
a node at depth `n`, the depth-`k` census law tends to its `v`-size-biased law pointwise, and the
family `j ↦ |Q_R(gen_k = j | a node at depth n) − ⟨j, v⟩ Q_R(gen_k = j) / v_R|` is summable at every
`n`, with sum tending to `0`. -/
theorem tendsto_cond_derivCensus_eq_critical_and_summable {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) (k : ℕ) :
    let L := G.rowsLaw Q hQ
    let condMass : (V → ℕ) → ℕ → ℝ := fun j n =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
          DerivationLaw.derivCensus τ k = j then DerivationLaw.derivMass L τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass L τ else 0).toReal
    let lim : (V → ℕ) → ℝ := fun j => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
      (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then
        DerivationLaw.derivMass L τ else 0).toReal / v R
    (∀ j : V → ℕ, Tendsto (condMass j) atTop (𝓝 (lim j))) ∧
    (∀ n : ℕ, Summable fun j : V → ℕ => |condMass j n - lim j|) ∧
    Tendsto (fun n => ∑' j : V → ℕ, |condMass j n - lim j|) atTop (𝓝 0) := by
  have h := tendsto_cond_derivCensus_eq_critical hQ hM hnl hu hv hum hvm huv R k
  exact ⟨h.1, summable_abs_cond_derivCensus_sub hQ
    (forall_mass_rowsLaw_eq_one_of_vecMul_eq hQ hM hu hum hnl) (fun S => (hv S).le) hvm R k, h.2⟩

end PricedGrammars.Skeleton
