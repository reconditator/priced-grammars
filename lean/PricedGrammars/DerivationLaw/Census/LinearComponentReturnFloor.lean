/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ComponentGrowthAssembly
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.DerivationLaw.Census.ComponentExitStrataBound
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.ComponentPressureRuleFree
import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
import PricedGrammars.DerivationLaw.Census.LowerComponentRateGap
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan

/-!
# The completed returns of a component carry its growth rate when no production re-enters it twice

A cyclic component of the dependency graph none of whose productions carries two distinct child
occurrences inside the component grows along a path: the in-component part of any derivation from
one of its rules is a chain, though the productions may branch freely into the components below.
This file proves that at such a component, when it is *lowest dominant* from a start, the
**completed returns** to the component's rules already carry its whole growth rate: past every
slack, the weighted sums of the completed returns at any of its rules reach the exponential of the
growth rate along the sizes those returns realise.

Two facts do the work. Grafting a return into a return adds the sizes and multiplies the own
factors, and — no production re-entering the component twice — determines the pair, so the weighted
return sums are supermultiplicative and the size-semigroup Fekete engine applies, the affine upper
bound coming from splicing a complete derivation into a return. And the Fekete limit is not smaller
than the growth rate: were it, a rate strictly between the two would bound the weighted sums of the
runs inside the component — each run composed with a fixed run back is a return — and also, the
component being lowest dominant, the growth rate of every rule the component references from outside
it; the split of a derivation at its exit from the component would then put the growth rate under
that rate, which is absurd.

## Main results

* `Skeleton.returnSum_eq_zero_of_not_mem` — off the sizes the returns realise the weighted
  return sums vanish.
* `Skeleton.shiftedSupermul_returnSum` — the weighted return sums in the form the
  size-semigroup Fekete engine consumes, with no shift and unit connecting factor.
* `Skeleton.exists_affine_log_returnSum_le` — an affine upper bound on their logarithms above
  the growth rate at the rule.
* `Skeleton.returnSum_le_of_feketeLim_le` — they are under a constant times the exponential of
  any rate above their Fekete limit.
* `Skeleton.returnSumFloor_of_realPressure_le` — the floor on them from a lower bound on their
  Fekete limit.
* `Skeleton.realPressure_le_feketeLim` — **the identification**: at a rule of a lowest dominant
  component no production of which re-enters it twice, the Fekete limit of the weighted return sums
  is at least the growth rate, at strictly positive rows on a skeleton where every rule has a
  complete derivation, at a nonnegative order where the growth rate from the start is finite.
* `Skeleton.linearDominantReturnSumFloor` — **the conclusion**: the completed returns of such a
  component carry its growth rate at drawn rows on a productive skeleton, at every nonnegative order
  at which the growth rate from the start is finite and at every rule of the component.
* `Skeleton.tsum_indicator_nodeCount_lt_le_exp` — at every proper, strictly positive,
  subcritical law, for some `c > 0` and `d`, at most
  `e^{cK + d}` derivations from `s` have fewer than `K` production applications.
* `Skeleton.exists_hasBoundedGaps_strataConvergeAlong_of_isDrawnRows` — at drawn rows on a
  productive skeleton, the strata of a lowest dominant component converge along occupied classes
  with bounded gaps, at a nonnegative order where the pressure is finite.

## Modeling decisions

* **Pricing coordinates.** Every quantity is a graded sum of derivation likelihoods at an order or a
  sum of fragment own factors at an order; the rows are the caller's: the conclusions for the
  completed returns and the strata are stated at drawn rows, the steps at strictly positive rows,
  and the count of short derivations at proper, strictly positive, subcritical rows. No probability
  row is formed, tilted, floored or edited, and no family of laws is indexed by the order.
* **Branching into the components below is unrestricted.** The only hypothesis on the component is
  that no production of one of its rules carries two distinct child occurrences inside the
  component; its productions may reference any number of rules of the components below, and nothing
  here reads the period of the in-component dependency graph, which ignores the finished branches a
  size counts.
* **Lowest dominance is used through two facts only**: that the component realises the growth rate
  from the start, and that the components strictly below it realise strictly less, which is what
  makes the part of a derivation left over after the exit carry a strictly smaller rate.
* **The rate is chosen strictly between the Fekete limit and the growth rate.** The argument is by
  contradiction and needs no limit interchange: a single real rate above both the Fekete limit and
  the cap below the component, and below the growth rate, is enough.
* **The size zero is absorbed by a constant.** A bare hole is a return of size
  zero, whose weighted sum is not governed by the Fekete slope; the bound carries a constant that
  covers it.

## Scope

Not proved here: anything at a component some production of which re-enters twice — that case is in
`PricedGrammars.DerivationLaw.Census.DoubleReferenceRejoin`; that a lowest dominant component
exists, or is unique; that the Fekete limit of the weighted return sums equals the growth rate at a
component that is *not* dominant, where the split at the exit gives nothing; any rate in the floor,
and none is available. No witness grammar is built. The count of short derivations gives no explicit
constants, only their existence with `c > 0`.

## Tags

cyclic component, completed return, supermultiplicativity, Fekete limit, growth rate, exit
-/
@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open BlockLift Condensation ProbabilityTheory.Occupancy Fekete

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Off the sizes a completed return realises the weighted return sum vanishes.** -/
theorem returnSum_eq_zero_of_not_mem {C : Finset V} {R : V} {a : ℕ}
    (ha : a ∉ G.returnSizes C R) (Q : G.ProdFun) (β : ℝ) : G.returnSum Q C R a β = 0 := by
  have : IsEmpty {ρ : G.CompletedReturn C R // ρ.size = a} := ⟨fun ρ => ha ⟨ρ.1, ρ.2⟩⟩
  exact tsum_empty

section Fekete

variable {C : Finset V} {Q : G.ProdFun} {R : V} {β : ℝ}

/-- **The weighted return sums in the form the Fekete engine consumes**: genuine
supermultiplicativity along the sizes the completed returns realise, with no shift and unit
connecting factor. Here `Q` is strictly positive, no production of the set `C` re-enters it twice,
the order `β` is nonnegative and `R` has a complete derivation. -/
theorem shiftedSupermul_returnSum (hE : ¬ G.EntersTwice C)
    (hQ : G.IsPositiveLaw Q) (hβ : 0 ≤ β) (τ : G.Derivation R) :
    ShiftedSupermul (fun a => (G.returnSum Q C R a β).toReal) (G.returnSizes C R) 0 1 := by
  refine ⟨one_pos, fun a ha => ?_, fun m hm n hn => ?_, fun m hm n hn => ?_⟩
  · exact ENNReal.toReal_pos (returnSum_pos hQ ha β).ne' (returnSum_ne_top hE hQ hβ a τ)
  · simpa using add_mem_returnSizes hm hn
  · have hle := returnSum_mul_returnSum_le hE hQ τ hβ m n
    have h1 : G.returnSum Q C R m β * G.returnSum Q C R n β ≠ ⊤ :=
      ENNReal.mul_ne_top (returnSum_ne_top hE hQ hβ m τ) (returnSum_ne_top hE hQ hβ n τ)
    have h2 := (ENNReal.toReal_le_toReal h1 (returnSum_ne_top hE hQ hβ (m + n) τ)).mpr hle
    rw [ENNReal.toReal_mul] at h2
    simpa using h2

/-- **An affine upper bound on the logarithms of the weighted return sums** above the growth rate at
the rule: splicing a fixed complete derivation into a return puts the return sum under a graded sum
divided by a positive one. Here `Q` is strictly positive, no production of the set `C` re-enters it
twice, the order `β` is nonnegative and `R` has a complete derivation. -/
theorem exists_affine_log_returnSum_le (hE : ¬ G.EntersTwice C)
    (hQ : G.IsPositiveLaw Q) (hβ : 0 ≤ β) (τ : G.Derivation R) (M : ℝ)
    (hM : G.pressure Q R β < (M : EReal)) :
    ∃ B : ℝ, ∀ a ∈ G.returnSizes C R,
      Real.log (G.returnSum Q C R a β).toReal ≤ M * a + B := by
  obtain ⟨B₀, hB₀⟩ := exists_affine_log_strataSum_le hQ R β M hM
  have htmem : DerivationLaw.nodeCount τ ∈ G.attainableSizes R := mem_attainableSizes.mpr ⟨τ,
      rfl⟩
  have hSt : 0 < (G.strataSum Q R (DerivationLaw.nodeCount τ) β).toReal :=
    ENNReal.toReal_pos (strataSum_pos_of_derivation Q β τ rfl (RootConditioning.prob_pos hQ τ)).ne'
      (strataSum_ne_top_of_isPositiveLaw hQ R (DerivationLaw.nodeCount τ) β)
  refine ⟨M * DerivationLaw.nodeCount τ + B₀
    - Real.log (G.strataSum Q R (DerivationLaw.nodeCount τ) β).toReal, fun a ha => ?_⟩
  have hrpos : 0 < (G.returnSum Q C R a β).toReal :=
    ENNReal.toReal_pos (returnSum_pos hQ ha β).ne' (returnSum_ne_top hE hQ hβ a τ)
  have hreal : (G.returnSum Q C R a β).toReal *
      (G.strataSum Q R (DerivationLaw.nodeCount τ) β).toReal
        ≤ (G.strataSum Q R (a + DerivationLaw.nodeCount τ) β).toReal := by
    have h2 := ENNReal.toReal_mono
      (strataSum_ne_top_of_isPositiveLaw hQ R (a + DerivationLaw.nodeCount τ) β)
      (returnSum_mul_strataSum_le hE hQ hβ a (DerivationLaw.nodeCount τ))
    rwa [ENNReal.toReal_mul] at h2
  have hlog : Real.log (G.returnSum Q C R a β).toReal +
      Real.log (G.strataSum Q R (DerivationLaw.nodeCount τ) β).toReal
        ≤ Real.log (G.strataSum Q R (a + DerivationLaw.nodeCount τ) β).toReal := by
    rw [← Real.log_mul hrpos.ne' hSt.ne']
    exact Real.log_le_log (mul_pos hrpos hSt) hreal
  have haff := hB₀ (a + DerivationLaw.nodeCount τ) (by
    rw [Nat.add_comm]
    exact add_mem_attainableSizes_of_mem_returnSizes htmem ha)
  push_cast at haff
  linarith

/-- **The weighted return sums are under a constant times the exponential of any rate above their
Fekete limit.** Off the sizes the returns realise they vanish; at a positive such size the Fekete
slope bounds the logarithm exactly; the size zero is absorbed by the constant. Here `Q` is strictly
positive, no production of the set `C` re-enters it twice, the order `β` is nonnegative, `R` has a
complete derivation, and the logarithms of the return sums have an affine upper bound `M·a + B` in
the size `a`. -/
theorem returnSum_le_of_feketeLim_le (hE : ¬ G.EntersTwice C)
    (hQ : G.IsPositiveLaw Q) (hβ : 0 ≤ β) (τ : G.Derivation R) {M B b : ℝ}
    (hB : ∀ a ∈ G.returnSizes C R, Real.log (G.returnSum Q C R a β).toReal ≤ M * a + B)
    (hLb : feketeLim (logShift (fun a => (G.returnSum Q C R a β).toReal) 0 1)
      (shiftSet (G.returnSizes C R) 0) ≤ b) (a : ℕ) :
    G.returnSum Q C R a β
      ≤ ENNReal.ofReal (max 1 ((G.returnSum Q C R 0 β).toReal)) *
          ENNReal.ofReal (Real.exp (b * a)) := by
  by_cases ha : a ∈ G.returnSizes C R
  · have hne : G.returnSum Q C R a β ≠ ⊤ := returnSum_ne_top hE hQ hβ a τ
    have hpos : 0 < (G.returnSum Q C R a β).toReal :=
      ENNReal.toReal_pos (returnSum_pos hQ ha β).ne' hne
    have hreal : (G.returnSum Q C R a β).toReal
        ≤ max 1 ((G.returnSum Q C R 0 β).toReal) * Real.exp (b * a) := by
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · simp
      · have hub := affine_ub_shiftSet (c := fun n => (G.returnSum Q C R n β).toReal)
          (A := G.returnSizes C R) (k₀ := 0) (w₀ := (1 : ℝ)) (M := M) (B := B) hB
        have hslope := le_feketeLim_mul hub (mem_shiftSet (k₀ := 0) ha) (by omega)
        rw [logShift_add_k₀] at hslope
        have hlog : Real.log (G.returnSum Q C R a β).toReal ≤ b * a := by
          have hann : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          push_cast at hslope
          nlinarith [hslope, hLb, hann, Real.log_one]
        calc (G.returnSum Q C R a β).toReal
            = Real.exp (Real.log (G.returnSum Q C R a β).toReal) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (b * a) := Real.exp_le_exp.mpr hlog
          _ ≤ max 1 ((G.returnSum Q C R 0 β).toReal) * Real.exp (b * a) := by
              nlinarith [le_max_left 1 ((G.returnSum Q C R 0 β).toReal), (Real.exp_pos (b * a)).le]
    calc G.returnSum Q C R a β = ENNReal.ofReal (G.returnSum Q C R a β).toReal :=
          (ENNReal.ofReal_toReal hne).symm
      _ ≤ ENNReal.ofReal (max 1 ((G.returnSum Q C R 0 β).toReal) * Real.exp (b * a)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (max 1 ((G.returnSum Q C R 0 β).toReal)) *
            ENNReal.ofReal (Real.exp (b * a)) :=
          ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left _ _))
  · rw [returnSum_eq_zero_of_not_mem ha]
    exact zero_le

/-- **The floor on the weighted return sums from a lower bound on their Fekete limit.** Here `Q` is
strictly positive, no production of the set `C` re-enters it twice, the order `β` is nonnegative and
`R` has a complete derivation. The growth rate at `R` is finite and at most that Fekete limit, and
the returns realise some positive size. -/
theorem returnSumFloor_of_realPressure_le (hE : ¬ G.EntersTwice C)
    (hQ : G.IsPositiveLaw Q) (hβ : 0 ≤ β) (τ : G.Derivation R)
    (hbot : G.pressure Q R β ≠ ⊥) (htop : G.pressure Q R β ≠ ⊤)
    {n₁ : ℕ} (hn₁ : n₁ ∈ G.returnSizes C R) (hn₁pos : 0 < n₁)
    (hL : G.realPressure Q R β
      ≤ feketeLim (logShift (fun a => (G.returnSum Q C R a β).toReal) 0 1)
          (shiftSet (G.returnSizes C R) 0)) :
    G.ReturnSumFloor Q C R β := by
  intro ε hε
  have hρ : ((G.realPressure Q R β : ℝ) : EReal) = G.pressure Q R β := by
    rw [realPressure_apply]
    exact EReal.coe_toReal htop hbot
  obtain ⟨B, hB⟩ := exists_affine_log_returnSum_le hE hQ hβ τ (G.realPressure Q R β + 1)
    (by rw [← hρ]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨N, hN⟩ := exists_forall_abs_log_sub_le (shiftedSupermul_returnSum hE hQ hβ τ) hB
    hn₁ hn₁pos hε
  refine ⟨N, fun a ha hNa => ?_⟩
  have habs := hN a ha hNa
  rw [abs_le] at habs
  have hann : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith [habs.1, hL, hann]

end Fekete

section Dominant

variable [DecidableEq V]

/-- **The Fekete limit of the weighted return sums at a rule of a lowest dominant component no
production of which re-enters it twice is the growth rate**, the direction that is not automatic.
Were it smaller, a rate strictly between it and the growth rate would bound the run sums inside the
component and — the component being lowest dominant — the rates of every rule the component
references from outside it, and the split of a derivation at its exit from the component would put
the growth rate under that rate. Here `Q` is strictly positive, every rule has a complete
derivation, the order `β` is nonnegative and the growth rate from the start `s` at `β` is finite. -/
theorem realPressure_le_feketeLim (w : ∀ U : V, G.Derivation U) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing) {s : V} {C : G.CycComponent}
    {β : ℝ} (hβ : 0 ≤ β) (hbot : G.pressure Q s β ≠ ⊥) (htop : G.pressure Q s β ≠ ⊤)
    (hC : G.IsLowestDominantComponent Q s C β) (hE : ¬ G.EntersTwice C.1) {R : V} (hR : R ∈ C.1) :
    G.realPressure Q R β
      ≤ feketeLim (logShift (fun a => (G.returnSum Q C.1 R a β).toReal) 0 1)
          (shiftSet (G.returnSizes C.1 R) 0) := by
  classical
  have heqp : G.pressure Q R β = G.pressure Q s β := by
    rw [pressure_eq_componentPressure hQ habs C β hR]
    exact hC.1.2
  have hbotR : G.pressure Q R β ≠ ⊥ := by rw [heqp]; exact hbot
  have htopR : G.pressure Q R β ≠ ⊤ := by rw [heqp]; exact htop
  have hρ : ((G.realPressure Q R β : ℝ) : EReal) = G.pressure Q R β := by
    rw [realPressure_apply]
    exact EReal.coe_toReal htopR hbotR
  by_contra hcon
  rw [not_le] at hcon
  have hcap : belowCap Q C β < G.pressure Q R β := by
    rw [heqp]
    exact belowCap_lt hQ habs hC hbot
  have hmax : max (belowCap Q C β)
      ((feketeLim (logShift (fun a => (G.returnSum Q C.1 R a β).toReal) 0 1)
        (shiftSet (G.returnSizes C.1 R) 0) : ℝ) : EReal)
      < ((G.realPressure Q R β : ℝ) : EReal) := by
    refine max_lt ?_ (EReal.coe_lt_coe_iff.mpr hcon)
    rw [hρ]
    exact hcap
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp hmax
  have hLb : feketeLim (logShift (fun a => (G.returnSum Q C.1 R a β).toReal) 0 1)
      (shiftSet (G.returnSizes C.1 R) 0) ≤ b :=
    le_of_lt (EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (le_max_right _ _) hb1))
  have hout : ∀ U : V, U ∉ C.1 → (∃ X ∈ C.1, Condensation.Refs G X U) →
      G.pressure Q U β < (b : EReal) := by
    rintro U hU ⟨X, hX, href⟩
    exact lt_of_le_of_lt (le_belowCap_of_not_mem hQ habs hX
        (Relation.TransGen.single (r := Condensation.Refs G) href) hU β)
      (lt_of_le_of_lt (le_max_left _ _) hb1)
  obtain ⟨B, hB⟩ := exists_affine_log_returnSum_le hE hQ hβ (w R) (G.realPressure Q R β + 1)
    (by rw [← hρ]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
  have hret := returnSum_le_of_feketeLim_le hE hQ hβ (w R) hB hLb
  have hrunT : ∀ T : V, ∃ Kt : ℝ≥0∞, Kt ≠ ⊤ ∧ ∀ a : ℕ,
      G.runSum Q C.1 R T a β ≤ Kt * ENNReal.ofReal (Real.exp (b * a)) := by
    intro T
    by_cases hTC : T ∈ C.1
    · obtain ⟨m, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin C.2 hTC hR)
      have hmpos : 0 < m.toFragment.nodeProd Q := Fragment.nodeProd_pos hQ m.toFragment
      have hwmpos : 0 < ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β :=
        ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hmpos) ENNReal.ofReal_ne_top
      have hwmtop : ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β ≠ ⊤ :=
        ENNReal.ofReal_rpow_ne_top hmpos β
      refine ⟨(ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β)⁻¹ *
        (ENNReal.ofReal (max 1 ((G.returnSum Q C.1 R 0 β).toReal)) *
          ENNReal.ofReal (Real.exp (b * m.size))), ?_, fun a => ?_⟩
      · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hwmpos.ne')
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      · have hexp : ENNReal.ofReal (Real.exp (b * ((a + m.size : ℕ) : ℝ)))
            = ENNReal.ofReal (Real.exp (b * m.size)) * ENNReal.ofReal (Real.exp (b * a)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          push_cast
          ring
        calc G.runSum Q C.1 R T a β
            = (ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β)⁻¹ *
                (ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β * G.runSum Q C.1 R T a β) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hwmpos.ne' hwmtop, one_mul]
          _ ≤ (ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β)⁻¹ *
                G.returnSum Q C.1 R (a + m.size) β :=
              mul_le_mul' le_rfl
                (runSum_mul_le_returnSum hE (fun S q => (hQ S q).le) hβ (w R) m a)
          _ ≤ (ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β)⁻¹ *
                (ENNReal.ofReal (max 1 ((G.returnSum Q C.1 R 0 β).toReal)) *
                  ENNReal.ofReal (Real.exp (b * ((a + m.size : ℕ) : ℝ)))) :=
              mul_le_mul' le_rfl (hret (a + m.size))
          _ = (ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β)⁻¹ *
                (ENNReal.ofReal (max 1 ((G.returnSum Q C.1 R 0 β).toReal)) *
                  ENNReal.ofReal (Real.exp (b * m.size))) *
                ENNReal.ofReal (Real.exp (b * a)) := by
              rw [hexp]
              ring
    · exact ⟨0, ENNReal.zero_ne_top, fun a => by
        rw [runSum_eq_zero_of_not_mem hTC]
        exact zero_le⟩
  choose Kt hKt hKtle using hrunT
  have hkey := pressure_le_of_runSum_le hR hQ hβ hout
    (K₂ := ∑ T : V, Kt T) (ENNReal.sum_ne_top.mpr fun T _ => hKt T)
    fun T a => le_trans (hKtle T a)
      (mul_le_mul' (Finset.single_le_sum (f := Kt) (fun _ _ => zero_le) (Finset.mem_univ T))
        le_rfl)
  rw [← hρ] at hkey
  exact absurd (EReal.coe_le_coe_iff.mp hkey) (not_le.mpr (EReal.coe_lt_coe_iff.mp hb2))

/-- **The completed returns of a lowest dominant component no production of which re-enters it twice
carry its growth rate.** At every nonnegative order at which the growth rate from the start is
finite, at every lowest dominant component none of whose productions carries two distinct child
occurrences inside the component, and at every rule of that component, the weighted sums of the
completed returns at that rule reach the exponential of the growth rate past every slack. Here `Q`
is drawn rows and `G` is productive. -/
theorem linearDominantReturnSumFloor (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    G.LinearDominantReturnSumFloor Q s := by
  intro β hβ hbot htop C hC hE R hR
  have habs : G.Absorbing := G.absorbing_iff_productive.mpr hprod
  have w : ∀ U : V, G.Derivation U := fun U => (habs U).some
  have hQp : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have heqp : G.pressure Q R β = G.pressure Q s β := by
    rw [pressure_eq_componentPressure hQp habs C β hR]
    exact hC.1.2
  obtain ⟨l, hl⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin C.2 hR hR)
  obtain ⟨n₁, hn₁, hn₁pos⟩ := exists_pos_mem_returnSizes l hl
  exact returnSumFloor_of_realPressure_le hE hQp hβ (w R) (by rw [heqp]; exact hbot)
    (by rw [heqp]; exact htop) hn₁ hn₁pos
    (realPressure_le_feketeLim w hQp habs hβ hbot htop hC hE hR)

end Dominant

end Skeleton

namespace Skeleton

open BlockLift Condensation ProbabilityTheory.Occupancy Fekete

open MeasureTheory Filter Topology in
open scoped NNReal in
/-- **Few short derivations at every positive law.** At proper, strictly positive, subcritical rows,
at most `e^{cK + d}` derivations from `s` apply fewer than `K` productions, for some `c > 0` and
`d`: a derivation of size `n` carries at least `q_min^n`, `q_min` the least value of the rows. -/
theorem tsum_indicator_nodeCount_lt_le_exp {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (s : V) : ∃ c d, (0 : ℝ) < c ∧ ∀ (K : ℕ),
    ∑' (τ : G.Derivation s),
        {τ | PricedGrammars.DerivationLaw.nodeCount τ < K}.indicator
          (fun _ ↦ (1 : ENNReal)) τ ≤
      ENNReal.ofReal (Real.exp (c * (↑K : ℝ) + d)) := by
  have : Nonempty ((R : V) × G.Production R) := by
    have hcard : 0 < Fintype.card (G.Production s) := Nat.pos_of_ne_zero (G.n_ne_zero s)
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 hcard
    exact ⟨⟨s, p⟩⟩
  have hQ := isDrawnRows_of_laws hPp hPpos hPsub
  have hl0 : 0 < G.leastCharge P := leastCharge_pos_of_isDrawnRows hQ
  have hl1 : G.leastCharge P ≤ 1 := leastCharge_le_one P hPp
  set L : ℝ := (G.leastCharge P)⁻¹ with hL
  have hL1 : 1 ≤ L := one_le_inv₀ hl0 |>.2 hl1
  refine ⟨1 + Real.log L, 0, by linarith [Real.log_nonneg hL1], fun K => ?_⟩
  have hcount : ∀ n : ℕ, (DerivationSizeCount.exactCount G s n : ℝ≥0∞) ≤ ENNReal.ofReal L ^ n := by
    intro n
    rw [← DerivationSizeCount.census_eq_exactCount G P s n]
    exact census_le_pow_inv_leastCharge hQ s n
  calc ∑' τ : G.Derivation s,
        {τ : G.Derivation s | DerivationLaw.nodeCount τ < K}.indicator
          (fun _ => (1 : ℝ≥0∞)) τ
      = ∑' τ : G.Derivation s,
          (fun n : ℕ => if n < K then (1 : ℝ≥0∞) else 0) (DerivationLaw.nodeCount τ) := by
        refine tsum_congr fun τ => ?_
        by_cases h : DerivationLaw.nodeCount τ < K
        · rw [Set.indicator_of_mem (by exact h)]
          exact (if_pos h).symm
        · rw [Set.indicator_of_notMem (by exact h)]
          exact (if_neg h).symm
    _ = ∑' n : ℕ, (DerivationSizeCount.exactCount G s n : ℝ≥0∞) *
          (if n < K then (1 : ℝ≥0∞) else 0) :=
        RigidDiscoveryExponent.tsum_of_nodeCount G s fun n => if n < K then 1 else 0
    _ = ∑ n ∈ Finset.range K, (DerivationSizeCount.exactCount G s n : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range K) fun n hn => by
          rw [if_neg (by simpa using hn), mul_zero]]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [if_pos (Finset.mem_range.1 hn), mul_one]
    _ ≤ ∑ _n ∈ Finset.range K, ENNReal.ofReal L ^ K := by
        refine Finset.sum_le_sum fun n hn => (hcount n).trans ?_
        exact pow_le_pow_right₀ (by simpa using hL1) (Finset.mem_range.1 hn).le
    _ = ENNReal.ofReal (K * L ^ K) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by linarith)]
    _ ≤ ENNReal.ofReal (Real.exp ((1 + Real.log L) * K + 0)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [add_zero, add_mul, one_mul, Real.exp_add, Real.exp_mul, Real.exp_log (by linarith),
          Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := Real.add_one_le_exp (K : ℝ)
        linarith

open Filter Topology MeasureTheory in
open scoped BigOperators in
/-- At drawn rows on a productive skeleton, the strata of a lowest dominant component
at a nonnegative order where the pressure is finite converge along occupied classes with bounded
gaps. -/
theorem exists_hasBoundedGaps_strataConvergeAlong_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) (β : ℝ) (hβ : (0 : ℝ) ≤ β)
    (hbot : G.pressure Q s β ≠ ⊥) (htop : G.pressure Q s β ≠ ⊤) (C : G.CycComponent)
    (hC : G.IsLowestDominantComponent Q s C β) (R : V) (hR : R ∈ (↑C : Finset V)) : ∃ n₀,
    PricedGrammars.Skeleton.HasBoundedGaps (G.occupiedClasses (↑C : Finset V) s R n₀)
    ∧ G.StrataConvergeAlong Q s (G.occupiedClasses (↑C : Finset V) s R n₀) β :=
  exists_hasBoundedGaps_strataConvergeAlong G hprod Q hQ s
    (linearDominantReturnSumFloor G hprod Q hQ s) β hβ hbot htop C hC R hR

end Skeleton

end PricedGrammars
