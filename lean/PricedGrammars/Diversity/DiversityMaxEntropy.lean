/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Charge.PreconditionAdmissible
import PricedGrammars.DerivationLaw.Entropy.ChargeMaxEntropy
import PricedGrammars.Diversity.DiversityLocality
import PricedGrammars.Sweep.Ramp.CounterLawDoors

/-!
# Maximum entropy at a fixed expected Diversity charge

On a productive skeleton, at the frozen Diversity charge `γ_D`, from any start
rule `s`: for every expected charge `c` strictly between the cheapest derivation's and
the charge of some derivation from `s`, the law of greatest entropy on the derivations from `s`
among the laws of expected charge `c` is drawn by the Diversity pricing at some share
vector. No reachability from `s` is assumed: the maximum-entropy theory of the skeleton
preconditioned at `s` is read back on the skeleton through the bijection of the derivations, and
the share vector found on the preconditioned cut skeleton is extended to the whole skeleton.

## Main results

* `Skeleton.diversityCharge_maxEntropy` — on a productive skeleton, for
  `Γ_min(s) < c` with some derivation from `s` of accumulated Diversity charge above `c`: some
  share vector `m` makes the likelihood of the Diversity rows at `(γ_D, m)` a law on the
  derivations from `s` of expected charge `c` and summable entropy series; every law of
  expected charge `c` has a summable entropy series of sum at most that, and equality
  forces the law to be the drawn one.

## Modeling decisions

* **Laws on derivations are real functions** `ν ≥ 0` with `HasSum ν 1`; the expected
  charge is a `HasSum` of `ν τ · Γ_{γ_D}(τ)`, the entropy the `tsum` of `Real.negMulLog ∘ ν`.
* **The cut law** is `τ ↦ τ.prob (G.diversityRows G.diversityExportVector m)`, the Diversity pricing
  at the frozen field and the share vector `m`. The share vector is the one the
  chart of the preconditioned cut skeleton assigns to the maximum-entropy rows, extended by equal
  shares at the rules `s` does not reach (`Skeleton.exists_isShareVector_restrictProdFun_eq`,
  in `PricedGrammars.ChargedOperator.ChargedSolve`).
* **Reach.** The derivations from `s` only read rules reachable from `s`; the maximum-entropy
  theory is applied to the preconditioned skeleton, which is an admissible grammar at `γ_D`.

## Scope

Only existence of the share vector is stated: shares at rules `s` does not reach are free and do
not change the law on the derivations from `s`. The parameter of the maximum-entropy family and
the value of the greatest entropy are not exposed here (they are in `maxEntropy_existsUnique` on
the preconditioned skeleton). The upper end of the range of `c` is carried as a hypothesis.

## Tags

maximum entropy, Diversity charge, share vector, preconditioning
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

/-- **Maximum entropy at a fixed expected Diversity charge, drawn by the Diversity pricing.** On a
productive skeleton, from a start `s`, for an expected Diversity charge
`c` above the cheapest derivation's and below some derivation's, some share vector `m` draws, at
the frozen Diversity charge, a law on the derivations from `s` of expected charge `c`
whose entropy is at least that of every law of expected charge `c`, with equality only
at the cut law. -/
theorem diversityCharge_maxEntropy (G : Skeleton V) (hG : G.Productive)
    (s : V) (c : ℝ) (hlo : G.minDerivationCharge G.diversityCharge s < c)
    (hhi : ∃ τ : G.Derivation s, c < τ.pathStat G.diversityCharge) :
    ∃ m : G.ProdFun, G.IsShareVector m ∧
      (∀ τ : G.Derivation s, 0 ≤ τ.prob (G.diversityRows G.diversityExportVector m)) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.diversityRows G.diversityExportVector m)) 1 ∧
      HasSum (fun τ : G.Derivation s =>
        τ.prob (G.diversityRows G.diversityExportVector m) * τ.pathStat G.diversityCharge) c ∧
      Summable (fun τ : G.Derivation s =>
        Real.negMulLog (τ.prob (G.diversityRows G.diversityExportVector m))) ∧
      ∀ ν : G.Derivation s → ℝ, (∀ τ, 0 ≤ ν τ) → HasSum ν 1 →
        HasSum (fun τ => ν τ * τ.pathStat G.diversityCharge) c →
          Summable (fun τ => Real.negMulLog (ν τ)) ∧
          ∑' τ, Real.negMulLog (ν τ) ≤
            ∑' τ : G.Derivation s,
              Real.negMulLog (τ.prob (G.diversityRows G.diversityExportVector m)) ∧
          (∑' τ, Real.negMulLog (ν τ) =
              ∑' τ : G.Derivation s,
                Real.negMulLog (τ.prob (G.diversityRows G.diversityExportVector m)) →
            ∀ τ, ν τ = τ.prob (G.diversityRows G.diversityExportVector m)) := by
  set G' := G.precondition s with hG'def
  set s' := G.reachStart s
  set γr := G.restrictProdFun s G.diversityCharge with hγr
  have hG' : G'.Productive := G.productive_precondition s fun R _ => hG R
  have hadm : G'.IsAdmissibleGrammar s' γr := G.isAdmissibleGrammar_precondition s
    (fun R _ => hG R) (fun R _ p => G.diversityCharge_pos R p)
  let e : G'.Derivation s' ≃ G.Derivation s :=
    Equiv.ofBijective _ (G.bijective_preconditionCoarsening_forget s s')
  have hpath : ∀ t, (e t).pathStat G.diversityCharge = t.pathStat γr := fun t =>
    G.pathStat_preconditionCoarsening_forget s G.diversityCharge t
  have hprob : ∀ (Q : G.ProdFun) t, (e t).prob Q = t.prob (G.restrictProdFun s Q) :=
    fun Q t => G.prob_preconditionCoarsening_forget s Q t
  have hmin : G'.minDerivationCharge γr s' = G.minDerivationCharge G.diversityCharge s := by
    rw [minDerivationCharge_eq, minDerivationCharge_eq, ← e.iInf_comp]
    simp only [hpath]
  have hhi' : ∃ t : G'.Derivation s', c < t.pathStat γr := by
    obtain ⟨τ, hτ⟩ := hhi
    exact ⟨e.symm τ, by rw [← hpath, e.apply_symm_apply]; exact hτ⟩
  obtain ⟨⟨θ, ⟨hθ, hc⟩, -⟩, hgibbs⟩ := maxEntropy_existsUnique hadm c (hmin ▸ hlo) hhi'
  obtain ⟨hq0, hq1, hent, hcomp⟩ := hgibbs θ hθ hc
  -- the share vector: the chart of the preconditioned cut skeleton, extended
  set pool' : {R : V // R ∈ G.reachSet s} → ℝ := fun R => G.diversityExportVector R.1
  have hpos' : ∀ R, 0 < pool' R := fun R => G.diversityExportVector_pos R.1
  have hcut := existsUnique_cutGraph_chart_eq_maxEntropyRows hadm hθ
  obtain ⟨m', ⟨hm', hchart⟩, -⟩ := hcut (Condensation.charge G' pool')
    (fun R p => Condensation.charge_pos G' pool' hpos' R p)
  obtain ⟨m, hm, hmr⟩ := exists_isShareVector_restrictProdFun_eq G s hm'
  subst hmr
  have hrows : G.restrictProdFun s (G.diversityRows G.diversityExportVector m) =
      G'.maxEntropyRows γr θ := by
    rw [← hchart]
    funext R p
    have h := (G.preconditionAgreement s R).diversityRows_transport hG hG'
      (pool := G.diversityExportVector) (pool' := pool') G.diversityExportVector_pos hpos' (fun _
          => rfl)
      hm.1 hm'.1 (fun _ _ => rfl) (G.reachRoot R.1) p
    exact h.symm
  have hlaw : ∀ t, (e t).prob (G.diversityRows G.diversityExportVector m) =
      t.prob (G'.maxEntropyRows γr θ) := fun t => by rw [hprob, hrows]
  set P := fun τ : G.Derivation s => τ.prob (G.diversityRows G.diversityExportVector m) with hP
  have hPe : P ∘ e = fun t => t.prob (G'.maxEntropyRows γr θ) := funext hlaw
  have hent' : HasSum (fun τ => Real.negMulLog (P τ))
      (θ * c + Real.log (G'.chargeCensus γr θ s').toReal) := by
    rw [← e.hasSum_iff]
    exact hent.congr_fun fun t => by simp only [Function.comp_apply, hP, hlaw]
  refine ⟨m, hm, fun τ => ?_, ?_, ?_, hent'.summable, fun ν hν0 hν1 hνc => ?_⟩
  · rw [← e.apply_symm_apply τ]
    exact (hlaw _).symm ▸ hq0 _
  · rw [← e.hasSum_iff, hPe]
    exact hq1
  · rw [← e.hasSum_iff]
    exact hc.congr_fun fun t => by simp only [Function.comp_apply, hlaw, hpath]
  · have hν1' : HasSum (ν ∘ e) 1 := e.hasSum_iff.2 hν1
    have hνc' : HasSum (fun t => (ν ∘ e) t * t.pathStat γr) c := by
      rw [← e.hasSum_iff] at hνc
      exact hνc.congr_fun fun t => by simp only [Function.comp_apply, hpath]
    obtain ⟨hs, hle, hiff⟩ := hcomp (ν ∘ e) (fun t => hν0 _) hν1' hνc'
    have hsum : ∑' τ, Real.negMulLog (ν τ) = ∑' t, Real.negMulLog ((ν ∘ e) t) :=
      (e.tsum_eq fun τ => Real.negMulLog (ν τ)).symm
    refine ⟨e.summable_iff.1 hs, ?_, fun heq τ => ?_⟩
    · rw [hsum, hent'.tsum_eq]
      exact hle
    · rw [hsum, hent'.tsum_eq] at heq
      have := hiff.1 heq (e.symm τ)
      rw [Function.comp_apply, e.apply_symm_apply] at this
      rw [this, ← hlaw, e.apply_symm_apply]

end Skeleton

end PricedGrammars
