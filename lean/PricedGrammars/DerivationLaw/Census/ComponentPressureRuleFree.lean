/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
public import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.Classical.Calculus.ExpGrowth
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.DerivationLaw.Census.CensusShapeTheory

/-!
# The growth rate of the derivation strata is the same at every rule of a cyclic component

The derivations from a rule, counted by size and weighted by a power of their likelihood, have an
exponential growth rate in the size. This file shows that rate does not drop along a path of
references, and therefore that it is one and the same at every rule of a cyclic component of the
dependency graph: from any rule of such a component one walks to any other and back, so the two
rates bound each other. The rate of a component — the supremum over its rules of the rate read at
that rule — is then realised at every rule of the component, and the rate of a component the start
reaches is at most the rate read from the start.

The transport is by grafting. Applying a production that references the reached rule, putting a
derivation of it at one occurrence and finishing the production's remaining occurrences off from a
fixed family of complete derivations, embeds the derivations of the reached rule in the derivations
of the reaching rule, adding a fixed number of production applications and multiplying the
likelihood by a fixed positive factor. A fixed factor and a fixed shift of the size index are both
invisible to an exponential growth rate, which is the only analytic input.

## Main results

Where rows appear they are strictly positive and every rule has a complete derivation; the last
bullet asks instead for drawn rows on a productive skeleton.

* `PadShiftGrowth.expGrowthSup_le_of_le_shift` — a fixed positive finite multiple of one
  sequence under a second read at a fixed shift of the index loses nothing in the rate (the
  exponential bounds it rests on are in `PricedGrammars.Classical.Calculus.ExpGrowth`).
* `Skeleton.exists_graft_pad`, `Skeleton.exists_pad_lift` — one reference step, and a
  whole reference path, lift the derivations injectively with a fixed change in size and in
  likelihood.
* `Skeleton.pressure_le_of_reflTransGen` — the growth rate does not drop along a reference
  path.
* `Skeleton.pressure_eq_of_mem_component` — two rules of one component of the reference
  digraph have
  the same growth rate.
* `Skeleton.pressure_eq_componentPressure` — **every rule of a cyclic component realises the
  component growth rate.**
* `Skeleton.componentPressure_le_pressure` — the growth rate of a component the start reaches
  is at most the growth rate from the start.
* `Skeleton.pressure_eq_componentPressure_of_isDrawnRows` — the pressure at drawn rows on a
  productive skeleton through the pressures of its components.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reweights or normalises a law: the rows are the
  caller's, the only hypothesis on them is strict positivity, and the strata are read exactly as
  they are defined. No probability row is edited and no family of laws is indexed by the order.
* **Strict positivity, not properness.** The rows are asked to be strictly positive, which is what
  makes the likelihood factor of a graft positive and lets the order be negative as well as
  positive; nothing asks the rows to sum to one.
* **Every order, of either sign.** The order is an arbitrary real. The factor a graft contributes
  is a positive finite value, so its power is positive and finite whatever the sign of the order,
  and the comparison of the strata needs no further case.
* **Cycles are never named.** A path of references is followed by grafting once per step; no cycle
  of the dependency graph is written as a list, and no normal form of a component is formed.
  Nothing here reads the period of the in-component dependency graph, which would ignore the
  subtrees hanging off the path and would confine the statements to components whose productions
  keep one occurrence inside the component.
* **The pad and the factor are exact.** The graft's size is the grafted derivation's size plus a
  pad fixed by the production and the filling family, and its likelihood is a fixed positive factor
  times the grafted derivation's; the comparison of the strata is therefore between one stratum and
  one shifted stratum, with no window of sizes.
* **The component is used only for mutual reachability.** The path along which the derivations are
  carried is not asked to stay inside the component: only that the two rules reach each other, which
  is what membership in one component of the dependency graph gives.

## Scope

Not proved here: that the growth rate from a start is the supremum of the component growth rates
over the components it reaches (only the direction that each reached component is under it); that a
dominant component exists; anything about the sizes at which a stratum is positive, about spans or
residues, or about convergence of the strata along any set of sizes; any closed form for a component
growth rate; any relation to a spectral radius, to a component radius or to a discovery exponent.
Finiteness of the strata is not addressed. No witness grammar is built.

## Tags

derivation strata, growth rate, cyclic component, graft, reference path, exponential growth
-/
@[expose] public section

open scoped ENNReal

open ExpGrowth Filter

namespace PricedGrammars

namespace PadShiftGrowth

/-- **A pad in the index loses nothing in the rate.** If a fixed positive finite multiple of one
sequence sits under a second sequence read at a fixed shift of the index, the first growth rate is
at most the second: the shift and the multiple are both invisible to the exponential rate. -/
theorem expGrowthSup_le_of_le_shift {u v : ℕ → ℝ≥0∞} {M : ℕ} {k : ℝ≥0∞} (hk0 : k ≠ 0)
    (hk : k ≠ ⊤) (h : ∀ n, k * u n ≤ v (n + M)) : expGrowthSup u ≤ expGrowthSup v := by
  by_contra hcon
  obtain ⟨b, hbv, hbu⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hcon)
  have hev : ∀ᶠ m : ℕ in atTop, v m ≤ ((b : EReal) * m).exp := eventually_le_exp hbv
  have hev' : ∀ᶠ n : ℕ in atTop,
      v (n + M) ≤ ((b : EReal) * (M : ℕ)).exp * ((b : EReal) * (n : ℕ)).exp := by
    filter_upwards [(Filter.tendsto_add_atTop_nat M).eventually hev] with n hn
    refine hn.trans (le_of_eq ?_)
    rw [← EReal.exp_add]
    congr 1
    push_cast
    rw [EReal.left_distrib_of_nonneg (Nat.cast_nonneg' n) (Nat.cast_nonneg' M)]
    exact add_comm _ _
  refine absurd (expGrowthSup_le_of_le_const_mul_exp (C := k⁻¹ * ((b : EReal) * (M : ℕ)).exp)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hk0) ?_) ?_) (not_le.mpr hbu)
  · simp only [ne_eq, EReal.exp_eq_top_iff]
    rw [← EReal.coe_natCast, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  · filter_upwards [hev'] with n hn
    calc u n = k⁻¹ * (k * u n) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hk0 hk, one_mul]
      _ ≤ k⁻¹ * (((b : EReal) * (M : ℕ)).exp * ((b : EReal) * (n : ℕ)).exp) :=
          by gcongr k⁻¹ * ?_; exact (h n).trans hn
      _ = k⁻¹ * ((b : EReal) * (M : ℕ)).exp * ((b : EReal) * (n : ℕ)).exp := (mul_assoc _ _ _).symm

end PadShiftGrowth


namespace Skeleton

open Condensation DerivationCount

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### One reference step -/

/-- **One reference step lifts the derivations with a fixed change in size and likelihood.**
Applying a production of `T` that references `S`, putting a derivation of `S` at one of its
occurrences of `S` and finishing off its remaining occurrences from a fixed family, adds a fixed
number of production applications and multiplies the likelihood by a fixed positive factor. Here `Q`
is strictly positive. -/
theorem exists_graft_pad {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {T S : V} (p : G.Production T)
    (hS : G.mult T p S ≠ 0) (fill : ∀ U : V, G.Derivation U) :
    ∃ (M : ℕ) (c : ℝ), 0 < c ∧ ∀ w : G.Derivation S,
      DerivationLaw.nodeCount (graft p w fill) = DerivationLaw.nodeCount w + M ∧
        Derivation.prob Q (graft p w fill) = c * Derivation.prob Q w := by
  classical
  set j : Σ U : V, Fin (G.mult T p U) := ⟨S, ⟨0, Nat.pos_of_ne_zero hS⟩⟩ with hj
  refine ⟨1 + ∑ z ∈ Finset.univ.erase j, DerivationLaw.nodeCount (fill z.1),
    Q T p * ∏ z ∈ Finset.univ.erase j, Derivation.prob Q (fill z.1),
    mul_pos (hQ T p) (Finset.prod_pos fun z _ => RootConditioning.prob_pos hQ (fill z.1)),
    fun w => ?_⟩
  set ch : ∀ U : V, Fin (G.mult T p U) → G.Derivation U := fun U i =>
    if h : U = S ∧ i.val = 0 then cast (by rw [h.1]) w else fill U with hch
  have hjval : ch j.1 j.2 = w := by
    change ch S ⟨0, Nat.pos_of_ne_zero hS⟩ = w
    simp [hch]
  have hother : ∀ z ∈ Finset.univ.erase j, ch z.1 z.2 = fill z.1 := by
    rintro ⟨U, i⟩ hz
    have hzj : (⟨U, i⟩ : Σ U : V, Fin (G.mult T p U)) ≠ j := Finset.ne_of_mem_erase hz
    have hneg : ¬(U = S ∧ i.val = 0) := by
      rintro ⟨rfl, hi⟩
      exact hzj (by simp [hj, Fin.ext_iff, hi])
    simp [hch, hneg]
  constructor
  · have hnode : DerivationLaw.nodeCount (graft p w fill)
        = 1 + ∑ z : Σ U : V, Fin (G.mult T p U), DerivationLaw.nodeCount (ch z.1 z.2) :=
      DerivationLaw.nodeCount_node p ch
    rw [hnode, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hjval,
      Finset.sum_congr rfl fun z hz => congrArg DerivationLaw.nodeCount (hother z hz)]
    omega
  · have hnode : Derivation.prob Q (graft p w fill)
        = Q T p * ∏ z : Σ U : V, Fin (G.mult T p U), Derivation.prob Q (ch z.1 z.2) :=
      Derivation.prob_node Q p ch
    rw [hnode, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hjval,
      Finset.prod_congr rfl fun z hz => congrArg (Derivation.prob Q) (hother z hz)]
    ring

/-! ### Lifting along a reference path -/

omit [DecidableEq V] in
/-- **Lifting along a reference path with a fixed change in size and likelihood.** Every derivation
of a reached rule is carried injectively to a derivation of the reaching rule, larger by a pad fixed
by the path and less likely by a positive factor fixed by the path. Here `Q` is strictly positive
and every rule has a complete derivation. -/
theorem exists_pad_lift {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing) {A B : V}
    (h : Relation.ReflTransGen (Refs G) A B) :
    ∃ (M : ℕ) (c : ℝ) (f : G.Derivation B → G.Derivation A), 0 < c ∧ Function.Injective f ∧
      ∀ w : G.Derivation B,
        DerivationLaw.nodeCount (f w) = DerivationLaw.nodeCount w + M ∧
          Derivation.prob Q (f w) = c * Derivation.prob Q w := by
  classical
  induction h with
  | refl => exact ⟨0, 1, id, one_pos, Function.injective_id, fun w => ⟨rfl, (one_mul _).symm⟩⟩
  | @tail U₁ U₂ _ hstep ih =>
      obtain ⟨M, c, f, hc, hfinj, hf⟩ := ih
      obtain ⟨p, hp⟩ := hstep
      obtain ⟨M', c', hc', hg⟩ :=
        exists_graft_pad hQ p hp (fun U => (habs U).some)
      refine ⟨M' + M, c' * c, fun w => f (graft p w (fun U => (habs U).some)), mul_pos hc' hc,
        hfinj.comp (CensusShape.graft_injective p hp _), fun w => ⟨?_, ?_⟩⟩
      · rw [(hf _).1, (hg w).1]
        omega
      · rw [(hf _).2, (hg w).2]
        ring

/-! ### The growth rate along reachability -/

omit [DecidableEq V] in
/-- **The growth rate of the derivation strata does not drop along a reference path.** The strata of
the reached rule sit, up to a fixed factor and a fixed pad in the size, under the strata of the
reaching rule, and neither the factor nor the pad is visible to the exponential rate. Here `Q` is
strictly positive and every rule has a complete derivation. -/
theorem pressure_le_of_reflTransGen {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing)
    {A B : V} (h : Relation.ReflTransGen (Refs G) A B) (β : ℝ) :
    G.pressure Q B β ≤ G.pressure Q A β := by
  classical
  obtain ⟨M, c, f, hc, hfinj, hf⟩ := exists_pad_lift hQ habs h
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal c ^ β := ENNReal.ofReal_rpow_pos hc β
  rw [G.pressure_eq Q B β, G.pressure_eq Q A β]
  refine PadShiftGrowth.expGrowthSup_le_of_le_shift (M := M) (k := ENNReal.ofReal c ^ β)
    hpos.ne' (ENNReal.ofReal_rpow_ne_top hc β) fun n => ?_
  · have hterm : ∀ w : G.Derivation B,
        (if DerivationLaw.nodeCount (f w) = n + M then
            ENNReal.ofReal (Derivation.prob Q (f w)) ^ β else 0)
          = ENNReal.ofReal c ^ β * (if DerivationLaw.nodeCount w = n then
              ENNReal.ofReal (Derivation.prob Q w) ^ β else 0) := by
      intro w
      rw [(hf w).1, (hf w).2, ENNReal.ofReal_mul hc.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      by_cases hn : DerivationLaw.nodeCount w = n
      · rw [if_pos (by omega), if_pos hn]
      · rw [if_neg (by omega), if_neg hn, mul_zero]
    calc ENNReal.ofReal c ^ β * G.strataSum Q B n β
        = ∑' w : G.Derivation B, (if DerivationLaw.nodeCount (f w) = n + M then
            ENNReal.ofReal (Derivation.prob Q (f w)) ^ β else 0) := by
          rw [G.strataSum_eq Q B n β, ← ENNReal.tsum_mul_left]
          exact (tsum_congr hterm).symm
      _ ≤ G.strataSum Q A (n + M) β := by
          rw [G.strataSum_eq Q A (n + M) β]
          exact ENNReal.tsum_comp_le_tsum_of_injective hfinj _

/-- **Two mutually reachable rules have the same growth rate of the derivation strata.** Here `Q` is
strictly positive and every rule has a complete derivation. -/
theorem pressure_eq_of_mem_component {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing)
    {U R S : V} (hR : R ∈ component G U) (hS : S ∈ component G U) (β : ℝ) :
    G.pressure Q R β = G.pressure Q S β := by
  rcases eq_or_ne R S with rfl | hne
  · rfl
  · exact le_antisymm
      (pressure_le_of_reflTransGen hQ habs
        (reach_of_mem_component_of_ne G hS hR hne.symm).to_reflTransGen β)
      (pressure_le_of_reflTransGen hQ habs
        (reach_of_mem_component_of_ne G hR hS hne).to_reflTransGen β)

/-- **Every rule of a cyclic component realises the component growth rate.** The component growth
rate is the supremum over the rules of the component of the growth rate read at that rule, and every
rule of the component attains it: no rule of the component is distinguished, and none has to be.
Here `Q` is strictly positive and every rule has a complete derivation. -/
theorem pressure_eq_componentPressure {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (habs : G.Absorbing) (C : G.CycComponent) (β : ℝ) {R : V} (hR : R ∈ C.1) :
    G.pressure Q R β = G.componentPressure Q C β := by
  have hcomp : component G R = C.1 := CensusShape.component_eq_of_mem_cycComponents C.2 hR
  refine le_antisymm (pressure_le_componentPressure Q hR β) (componentPressure_le Q fun S hS => ?_)
  exact le_of_eq (pressure_eq_of_mem_component hQ habs (hcomp ▸ hS) (mem_component_self G R) β)

/-- **The growth rate of a component the start reaches is at most the growth rate from the start.**
Here `Q` is strictly positive and every rule has a complete derivation. -/
theorem componentPressure_le_pressure {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (habs : G.Absorbing) {C : G.CycComponent} {s : V} (h : ∃ R ∈ C.1, R ∈ Condensation.downClosure G
        s) (β : ℝ) :
    G.componentPressure Q C β ≤ G.pressure Q s β := by
  obtain ⟨R, hRC, hRs⟩ := h
  rw [← pressure_eq_componentPressure hQ habs C β hRC]
  rcases (mem_downClosure G s R).mp hRs with rfl | hreach
  · exact le_rfl
  · exact pressure_le_of_reflTransGen hQ habs hreach.to_reflTransGen β

open Topology MeasureTheory in
open scoped BigOperators in
/-- **Every rule of a cyclic component has the pressure of the component, at drawn rows.** At drawn
rows on a productive skeleton, the pressure at any rule `R` of a cyclic component `C`, at every
order `β`, is the component pressure of `C`. -/
theorem pressure_eq_componentPressure_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q)
    (C : G.CycComponent) (β : ℝ) {R : V} (hR : R ∈ (↑C : Finset V)) : G.pressure Q R β =
    G.componentPressure Q C β :=
  pressure_eq_componentPressure (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (G.absorbing_iff_productive.mpr hprod) C β hR

end Skeleton

end PricedGrammars
