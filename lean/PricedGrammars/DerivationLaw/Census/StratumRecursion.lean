/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
import PricedGrammars.Classical.Topology.PiTsum

/-!
# The stratum sums of a row assignment split at the root of a derivation

The stratum sum `S^R_n(β) = Σ_{|τ| = n} P(τ)^β` reads the complete derivations from a rule `R`
of one size at a time. This file proves the recursion it satisfies in the size: a derivation of
size `n ≥ 1` from `R` is a production `p` applied to its offspring, one derivation for
each reference of `p` counted with multiplicity, whose sizes add up to `n − 1`. Summing the
`β`-th power of the derivation probability over the derivations of size `n` therefore splits as

`S^R_n(β) = Σ_p Q(p|R)^β · Σ_{(n_i) : Σ_i n_i = n − 1} Π_i S^{S_i}_{n_i}(β)`,

the inner sum running over the size profiles of the offspring — the maps from the reference index
`Σ_T Fin (c_p(T))` to `ℕ` that add up to `n − 1`. At `n = 1` the profile sum has an empty product
only when the production has no reference at all, so the size-one stratum sum collects exactly
the productions all of whose multiplicities vanish.

## Main results

* `SelfLoopCensus.strataSum_root_split` — **the recursion.** At nonnegative rows and every real
  order, the stratum sum at size `n ≥ 1` is the production sum of the row factor times the sum over
  the offspring's size profiles of the product of their stratum sums.
* `SelfLoopCensus.strataSum_size_one` — **the base.** At nonnegative rows the size-one stratum sum
  is the sum of the row factors over the productions all of whose multiplicities vanish. At size
  zero the stratum sum vanishes (`Skeleton.strataSum_zero`).
* `Skeleton.strataSum_eq_sum_stratum` — the stratum sum is a finite sum over the derivations
  of the given size.
* `Skeleton.strataSum_ne_top_of_nonneg` — at a nonnegative order it is finite, for any rows.
* `Skeleton.tendsto_strataSum` — it is continuous in the rows at a fixed size and order.
* `SelfLoopCensus.tsum_offspring_single` — a production with a single reference contributes the
  referenced rule's stratum sum at the preceding size.
* `Skeleton.strataSum_zero_ne_top`, `Skeleton.strataSum_one_ne_top` — the size strata at
  the orders zero and one are finite.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reweights or normalises a law: the rows `Q` are the
  caller's, the only hypothesis on them is nonnegativity, and the `β`-th powers are taken in
  `[0, ∞]` of `ENNReal.ofReal` of the derivation probability, exactly as the stratum sum is
  defined. At a priced grammar the rows are the pricing output and the row factor is the weight
  form of the production, definitionally; no separate statement is needed for that reading.
* **The size profile index.** The offspring of `p` are indexed by the sigma type `Σ T, Fin (c_p(T))`
  of the references of `p` with multiplicity, and a size profile is a map from that index to `ℕ`
  with a prescribed total. The profile sum is a `tsum` over the subtype of such maps, so neither an
  enumeration of the compositions of `n − 1` nor a decidable equality on profiles enters the
  statement.
* **Every real order.** The power of the likelihood of a derivation is split over its factors as the
  power of a finite product of finite values, which factors at every order, negative ones included.
  At the rows of a priced law, which are proper (`Skeleton.isProperLaw_of_isDrawnRows`) and so
  nonnegative, no further hypothesis is left.
* **Two summation lemmas come from other modules.** The graded factorisation of a `Π`-indexed sum
  in `[0, ∞]` is `ENNReal.tsum_pi_prod_graded` of
  `PricedGrammars.Classical.Topology.PiTsum`, and
  the root split of a sum
  over the complete derivations from a rule, for an arbitrary summand of the production and the
  offspring, is `DerivationLaw.tsum_derivation_offspring` of
  `PricedGrammars.DerivationLaw.BranchingProcess.Extinction`.
* **Truncated subtraction.** The recursion is stated at `1 ≤ n`, with the offspring's total size
  written `n - 1` in `ℕ`; at `n = 0` the right-hand side would read the same total `0` while the
  left side vanishes, so the hypothesis is carried rather than the size written as a successor.

## Scope

1. **No growth rate.** Beyond the identities, the finiteness of one stratum sum at a nonnegative
   order and its continuity in the rows at a fixed size, nothing is said here about the pressure,
   a discovery exponent, a counting function, or a certificate read off a grid of parameters.
2. **The recursion claims no finiteness.** Both sides live in `[0, ∞]` and, at a negative order,
   either may be `⊤`; the recursion is an identity of extended values, not a
   summability statement.
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace PricedGrammars

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace SelfLoopCensus

open Skeleton

/-- **The stratum recursion at every real order.** At a rule and nonnegative rows the stratum sum at
a size `n ≥ 1` splits at the root of the derivation: it is the sum over the productions `p` of the
row factor `Q(p|R)^β` times the sum, over the size profiles of the offspring of `p` totalling `n −
1`, of the product of the children's stratum sums at their profile sizes. The likelihood of the
offspring is a finite product of finite values, whose power factors whatever the sign of the order.
-/
theorem strataSum_root_split (Q : G.ProdFun) (hQ : ∀ (T : V) (q : G.Production T), 0 ≤ Q T q) (β :
    ℝ)
    {R : V} {n : ℕ} (hn : 1 ≤ n) :
    G.strataSum Q R n β
      = ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, G.strataSum Q i.1 (f.val i) β := by
  classical
  rw [G.strataSum_eq Q R n β,
    DerivationLaw.tsum_derivation_offspring
      (fun τ => if DerivationLaw.nodeCount τ = n then ENNReal.ofReal (τ.prob Q) ^ β else 0)
      (fun p c => ENNReal.ofReal (Q R p) ^ β *
        if ∑ z, DerivationLaw.nodeCount (c z) = n - 1 then
          ∏ z, ENNReal.ofReal (Skeleton.Derivation.prob Q (c z)) ^ β else 0) ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.tsum_mul_left]
    refine congrArg (fun y : ℝ≥0∞ => ENNReal.ofReal (Q R p) ^ β * y) ?_
    rw [ENNReal.tsum_pi_prod_graded
      (fun (z : Σ T : V, Fin (G.mult R p T)) (w : G.Derivation z.1) =>
        DerivationLaw.nodeCount w)
      (fun (z : Σ T : V, Fin (G.mult R p T)) (w : G.Derivation z.1) =>
        ENNReal.ofReal (Skeleton.Derivation.prob Q w) ^ β) (n - 1)]
    exact tsum_congr fun f =>
      Finset.prod_congr rfl fun i _ => (G.strataSum_eq Q i.1 (f.val i) β).symm
  · intro p ch
    have hsplit : ENNReal.ofReal
          (Skeleton.Derivation.prob Q (Skeleton.Derivation.node p ch)) ^ β
        = ENNReal.ofReal (Q R p) ^ β *
            ∏ z : (Σ T : V, Fin (G.mult R p T)),
              ENNReal.ofReal (Skeleton.Derivation.prob Q (ch z.1 z.2)) ^ β := by
      rw [Skeleton.Derivation.prob_node, ENNReal.ofReal_mul (hQ R p),
        ENNReal.ofReal_prod_of_nonneg fun z _ =>
          Skeleton.Derivation.prob_nonneg hQ (ch z.1 z.2),
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
        ← ENNReal.prod_rpow_of_ne_top fun _ _ => ENNReal.ofReal_ne_top]
    by_cases hc : ∑ z : (Σ T : V, Fin (G.mult R p T)),
        DerivationLaw.nodeCount (ch z.1 z.2) = n - 1
    · have hsize : DerivationLaw.nodeCount (Skeleton.Derivation.node p ch) = n := by
        rw [DerivationLaw.nodeCount_node]; omega
      rw [if_pos hsize, if_pos hc, hsplit]
    · have hsize :
          ¬ DerivationLaw.nodeCount (Skeleton.Derivation.node p ch) = n := by
        rw [DerivationLaw.nodeCount_node]; omega
      rw [if_neg hsize, if_neg hc, mul_zero]

/-- **The base of the stratum recursion at every real order**, at nonnegative rows: the derivations
of size one are the productions with no reference, each carrying its own row factor. -/
theorem strataSum_size_one (Q : G.ProdFun) (hQ : ∀ (T : V) (q : G.Production T), 0 ≤ Q T q)
    (β : ℝ) (R : V) :
    G.strataSum Q R 1 β
      = ∑ p : G.Production R, if ∀ T : V, G.mult R p T = 0 then ENNReal.ofReal (Q R p) ^ β else 0
          := by
  classical
  rw [strataSum_root_split Q hQ β le_rfl]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hzero : ∀ f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = 1 - 1},
      f = ⟨fun _ => 0, by simp⟩ :=
    fun f => Subtype.ext (funext fun i =>
      Finset.sum_eq_zero_iff.mp f.2 i (Finset.mem_univ i))
  rw [tsum_eq_single ⟨fun _ => 0, by simp⟩ fun f hf => absurd (hzero f) hf]
  by_cases hm : ∀ T : V, G.mult R p T = 0
  · have hempty : IsEmpty (Σ T : V, Fin (G.mult R p T)) := by
      refine ⟨fun z => ?_⟩
      have hlt := z.2.isLt
      have h0 := hm z.1
      omega
    rw [if_pos hm, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  · obtain ⟨T, hT⟩ := not_forall.mp hm
    have hz : (⟨T, ⟨0, Nat.pos_of_ne_zero hT⟩⟩ : Σ T : V, Fin (G.mult R p T)) ∈
        (Finset.univ : Finset (Σ T : V, Fin (G.mult R p T))) := Finset.mem_univ _
    rw [if_neg hm, Finset.prod_eq_zero hz (G.strataSum_zero Q β),
      mul_zero]

end SelfLoopCensus

namespace Skeleton

variable (G)

end Skeleton

open Filter in
open scoped ENNReal in
/-- **A production with a single reference has a single offspring.** -/
theorem SelfLoopCensus.card_offspring_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {R S : V} {p : G.Production R}
    (h : ∀ (T : V), G.mult R p T = if T = S then (1 : ℕ) else (0 : ℕ)) : Fintype.card ((T : V) × Fin
    (G.mult R p T)) = (1 : ℕ) := by
  rw [Fintype.card_sigma]
  simp [h]

open Filter in
open scoped ENNReal in
/-- **The offspring of a production with a single reference form a subsingleton.** -/
theorem SelfLoopCensus.subsingleton_offspring {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {R S : V} {p : G.Production R}
    (h : ∀ (T : V), G.mult R p T = if T = S then (1 : ℕ) else (0 : ℕ)) : Subsingleton ((T : V) × Fin
    (G.mult R p T)) :=
  Fintype.card_le_one_iff_subsingleton.1 (le_of_eq (card_offspring_eq_one h))

open Filter in
open scoped ENNReal in
/-- **A production with a single reference contributes the census of the referenced rule at the
preceding size**: it has a single offspring, at that one reference, so exactly one profile of its
offspring totals that
size. -/
theorem SelfLoopCensus.tsum_offspring_single {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {R S : V} {p : G.Production R}
    (h : ∀ (T : V), G.mult R p T = if T = S then (1 : ℕ) else (0 : ℕ)) (Q : G.ProdFun) (β : ℝ)
    (m : ℕ) :
    ∑' (f : { f : (T : V) × Fin (G.mult R p T) → ℕ // ∑ i, f i = m }),
      ∏ i, G.strataSum Q i.fst ((↑f : (T : V) × Fin (G.mult R p T) → ℕ) i) β
      = G.strataSum Q S m β := by
  have hsub := subsingleton_offspring h
  have hone : G.mult R p S = 1 := by rw [h]; simp
  have hlt : 0 < G.mult R p S := by rw [hone]; exact Nat.one_pos
  have hsum : ∀ g : (Σ T : V, Fin (G.mult R p T)) → ℕ,
      ∑ i, g i = g ⟨S, ⟨0, hlt⟩⟩ :=
    fun g => Finset.sum_eq_single_of_mem (⟨S, ⟨0, hlt⟩⟩ : (T : V) × Fin (G.mult R p T))
      (Finset.mem_univ _) fun b _ hb => absurd (Subsingleton.elim b ⟨S, ⟨0, hlt⟩⟩) hb
  have hprod : ∀ g : (Σ T : V, Fin (G.mult R p T)) → ℕ,
      (∏ i, G.strataSum Q i.1 (g i) β) = G.strataSum Q S (g ⟨S, ⟨0, hlt⟩⟩) β :=
    fun g => Finset.prod_eq_single_of_mem (⟨S, ⟨0, hlt⟩⟩ : (T : V) × Fin (G.mult R p T))
      (Finset.mem_univ _) fun b _ hb => absurd (Subsingleton.elim b ⟨S, ⟨0, hlt⟩⟩) hb
  have hmem : ∑ i, (fun _ : (Σ T : V, Fin (G.mult R p T)) => m) i = m := hsum _
  refine (tsum_eq_single ⟨fun _ => m, hmem⟩ fun g hg => absurd ?_ hg).trans ?_
  · refine Subtype.ext (funext fun i => ?_)
    have hi : g.val i = g.val ⟨S, ⟨0, hlt⟩⟩ := by rw [Subsingleton.elim i ⟨S, ⟨0, hlt⟩⟩]
    rw [hi, ← hsum g.val, g.2]
  · rw [hprod]

namespace SelfLoopCensus

open Filter

/-- **A terminating production has no offspring.** -/
theorem isEmpty_offspring {R : V} {p : G.Production R} (h : ∀ T, G.mult R p T = 0) :
    IsEmpty ((T : V) × Fin (G.mult R p T)) := by
  refine ⟨fun i => ?_⟩
  have hlt := i.2.isLt
  have h0 := h i.1
  omega

/-- **A terminating production contributes nothing past size one**: it has no offspring, so no
profile of its offspring totals a positive size. -/
theorem tsum_offspring_exit {R : V} {p : G.Production R} (h : ∀ T, G.mult R p T = 0) (Q : G.ProdFun)
    (β : ℝ) {m : ℕ} (hm : m ≠ 0) :
    (∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = m},
      ∏ i, G.strataSum Q i.1 (f.val i) β) = 0 := by
  have hE := isEmpty_offspring h
  have hempty : IsEmpty {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = m} := by
    refine ⟨fun f => ?_⟩
    have hsum : ∑ i : (Σ T : V, Fin (G.mult R p T)), f.val i = 0 := by
      simp [Finset.univ_eq_empty]
    exact hm (by rw [← f.2, hsum])
  exact tsum_empty

end SelfLoopCensus

open Filter Topology in
/-- **The stratum sum is a finite sum** over the derivations from `s` of size `n`. -/
theorem Skeleton.strataSum_eq_sum_stratum {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (s : V) (n : ℕ) (β : ℝ) :
    G.strataSum Q s n β = ∑ τ ∈
    (PricedGrammars.DerivationLaw.GradedCensusStratum.finite_stratum n s).toFinset,
    ENNReal.ofReal (PricedGrammars.Skeleton.Derivation.prob Q τ) ^ β := by
  set hfin := DerivationLaw.GradedCensusStratum.finite_stratum (G := G) n s
  rw [strataSum_eq, tsum_eq_sum (s := hfin.toFinset)]
  · exact Finset.sum_congr rfl fun τ hτ => if_pos (hfin.mem_toFinset.1 hτ)
  · intro τ hτ
    exact if_neg fun h => hτ (hfin.mem_toFinset.2 h)

open Filter Topology in
/-- **The stratum sum is finite at every nonnegative order**, whatever the rows. -/
theorem Skeleton.strataSum_ne_top_of_nonneg {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (s : V) (n : ℕ) {β : ℝ}
    (hβ : (0 : ℝ) ≤ β) : G.strataSum Q s n β ≠ ⊤ := by
  rw [strataSum_eq_sum_stratum]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.rpow_ne_top_of_nonneg hβ ENNReal.ofReal_ne_top

open Filter Topology in
/-- **The stratum sum is continuous in the rows** at a fixed size and order: along any filter,
rows converging entry by entry give stratum sums converging to the stratum sum of the limit rows.
A stratum sum is a finite sum of powered products of row entries. -/
theorem Skeleton.tendsto_strataSum {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {ι : Type*} {l : Filter ι} {Q : ι → G.ProdFun}
    {Q₀ : G.ProdFun}
    (h : ∀ (R : V) (p : G.Production R), Filter.Tendsto (fun i ↦ Q i R p) l (nhds (Q₀ R p))) (s : V)
    (n : ℕ) (β : ℝ) : Filter.Tendsto (fun i ↦ G.strataSum (Q i) s n β) l (nhds (G.strataSum Q₀ s n
    β)) := by
  simp only [strataSum_eq_sum_stratum]
  refine tendsto_finsetSum _ fun τ _ => ?_
  refine ((ENNReal.continuous_rpow_const (y := β)).tendsto _).comp (ENNReal.tendsto_ofReal ?_)
  simp only [Derivation.prob_eq_prod_pow_useCount]
  exact tendsto_finsetProd _ fun T _ => tendsto_finsetProd _ fun p _ => (h T p).pow _

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
/-- The size stratum at order zero (the number of derivations of a size) is finite. -/
theorem Skeleton.strataSum_zero_ne_top {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (s : V) (n : ℕ) : G.strataSum Q s
    n (0 : ℝ) ≠ ⊤ :=
  strataSum_ne_top_of_nonneg Q s n le_rfl

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
/-- The size stratum at order one (the mass of the derivations of a size) is finite. -/
theorem Skeleton.strataSum_one_ne_top {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (s : V) (n : ℕ) : G.strataSum Q s
    n (1 : ℝ) ≠ ⊤ :=
  strataSum_ne_top_of_nonneg Q s n zero_le_one

end PricedGrammars
