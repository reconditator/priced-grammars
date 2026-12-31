/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar
import PricedGrammars.Pricing.PoleLimit

/-!
# An irreducible mean matrix: one cyclic component, and the read-off at the low end of the dial

On a finite skeleton, let `Q` be a law whose mean matrix `M_Q` is irreducible. Then every rule
reaches every rule in the dependency graph, so the set of all rules is one component, and it is
cyclic; its radius is the radius of `M_Q`. At a positive charge and a strictly positive proper law
with a positive vector `v` fixed by `M_Q` (a critical law), the read-off at share scale `𝔰` tends,
as `𝔰` falls to the radius, to `n_R` times the size-biased production law at `R`,
`p ↦ Q(p|R)·Σ_S c_p(S)·v(S)/v(R)` — the law by which a derivation conditioned to reach a great depth
chooses its root production (`Skeleton.tendsto_root_cond_lt_height`, under its own hypotheses).

## Main results

* `Skeleton.reach_of_isIrreducible_meanMatrix` — at an irreducible `M_Q` every rule reaches every
  rule (along a nonempty path), at any `Q`.
* `Skeleton.univ_mem_cycComponents_of_isIrreducible` — at an irreducible `M_Q`, on a nonempty
  rule set, the set of all rules is a cyclic component and its component radius is the radius of
  `M_Q`; no positivity of `Q` is assumed.
* `Skeleton.tendsto_shareScaleReadOff_of_isIrreducible` — on a skeleton, at a positive
  charge, a strictly positive proper law with irreducible `M_Q` and a positive `v` with
  `M_Q v = v`: the read-off `m′(𝔰)_p` tends to `n_R·Q(p|R)·Σ_S c_p(S)·v(S)/v(R)` as `𝔰 ↓ ρ(M_Q)`.

## Modeling decisions

* **Irreducibility** is Mathlib's `Matrix.IsIrreducible`: nonnegative entries and a strongly
  connected quiver of positive entries, every pair joined by a path of positive length.
* **The limit is written in closed form**: the size-biased production law on all rules
  (`Skeleton.sizeBiasedLaw` at `Finset.univ`) read at the given eigenvector `v` through
  `Skeleton.sizeBiasedLaw_univ_eq_of_isIrreducible`, times the production count `n_R`.
* **The dial** is the share scale `𝔰` of `Skeleton.shareScaleReadOff`, approached from above.

## Scope

* The component statement is stated on a nonempty rule set.
* The limit statement carries irreducibility of `M_Q`, the hypotheses of
  `Skeleton.tendsto_shareScaleReadOff_sizeBiasedShares` (a positive charge, a strictly positive
  proper law) and a positive fixed vector of `M_Q`; at a reducible mean matrix the limit on a
  component of radius `ρ(M_Q)` is that theorem's. At a reducible mean matrix the limit at a rule can
  depend on the charge (`PricedGrammars.ReducibleDeepRootWitness.readOffLimit_depends_on_charge`).
* Finite skeletons only.

## Tags

irreducible mean matrix, cyclic component, spectral radius, size-biased production law, read-off,
share scale, critical law
-/

@[expose] public section

open scoped Topology
open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **At an irreducible mean matrix every rule reaches every rule** in the dependency graph,
along a nonempty path. -/
theorem reach_of_isIrreducible_meanMatrix {Q : G.ProdFun} (hM : (G.meanMatrix Q).IsIrreducible)
    (R S : V) : Condensation.ReachByStep G R S := by
  let := (G.meanMatrix Q).toQuiver
  have hrefs : ∀ {a b : V}, (a ⟶ b) → Condensation.Refs G a b := fun e =>
    refs_of_meanMatrix_ne_zero e.down.ne'
  have hpath : ∀ {a b : V} (p : Quiver.Path a b),
      Relation.ReflTransGen (Condensation.Refs G) a b := by
    intro a b p
    induction p with
    | nil => exact .refl
    | cons _ e ih => exact ih.tail (hrefs e)
  obtain ⟨p, hp⟩ := hM.connected R S
  cases p with
  | nil => simp at hp
  | cons p e => exact Relation.TransGen.tail' (hpath p) (hrefs e)

/-- **At an irreducible mean matrix all rules form one cyclic component** whose radius is the
radius of the mean matrix, on a nonempty rule set. -/
theorem univ_mem_cycComponents_of_isIrreducible [Nonempty V] {Q : G.ProdFun}
    (hM : (G.meanMatrix Q).IsIrreducible) :
    Finset.univ ∈ Condensation.cycComponents G ∧
      (G.meanMatrix Q).componentRadius Finset.univ = (G.meanMatrix Q).realRadius := by
  have hreach := reach_of_isIrreducible_meanMatrix hM
  obtain ⟨R⟩ := ‹Nonempty V›
  have hcomp : Condensation.component G R = Finset.univ :=
    Finset.eq_univ_of_forall fun S =>
      (Condensation.mem_component_iff G R S).mpr (Or.inr ⟨hreach R S, hreach S R⟩)
  refine ⟨(Condensation.mem_cycComponents G _).mpr ⟨R, fun hac => ?_, hcomp⟩, ?_⟩
  · obtain ⟨hsing, hnot⟩ := hac
    obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp (hreach R R)
    have hb' : b ∈ Condensation.component G R := hcomp ▸ Finset.mem_univ b
    rw [hsing, Finset.mem_singleton] at hb'
    exact hnot (hb' ▸ hb)
  · rw [Matrix.componentRadius, Finset.coe_univ, Matrix.blockOn_univ]

/-- **The read-off at the low end of the dial, at an irreducible critical law**: on a
skeleton, at a positive charge and a strictly positive proper law `Q` whose mean matrix is
irreducible with a positive fixed vector `v`, the read-off `m′(𝔰)_p` at a production `p` of `R`
tends to `n_R·Q(p|R)·Σ_S c_p(S)·v(S)/v(R)` as `𝔰` falls to the radius of `M_Q`: the production
count times the size-biased production law. -/
theorem tendsto_shareScaleReadOff_of_isIrreducible (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {v : V → ℝ}
    (hv : ∀ R, 0 < v R) (hvm : G.meanMatrix Q *ᵥ v = v) (R : V) (p : G.Production R) :
    Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] (G.meanMatrix Q).realRadius)
      (𝓝 ((G.n R : ℝ) * (Q R p * (∑ S, (G.mult R p S : ℝ) * v S) / v R))) := by
  have : Nonempty V := ⟨R⟩
  obtain ⟨hC, hr⟩ := univ_mem_cycComponents_of_isIrreducible hM
  have h := tendsto_shareScaleReadOff_sizeBiasedShares G γ hγ Q hQ hQpos _ hC hr R
    (Finset.mem_univ R) p
  rwa [sizeBiasedShares, sizeBiasedLaw_univ_eq_of_isIrreducible hM hv hvm p] at h

end Skeleton

end PricedGrammars
