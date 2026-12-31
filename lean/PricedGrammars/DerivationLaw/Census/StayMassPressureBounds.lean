/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.Pricing.ChargeDepthTail
import PricedGrammars.Skeleton.ComponentShape

/-!
# The pressure between two stay masses, where every production carries at most one reference

A stay of a rule is a production that references a rule of the rule's own component. The powered
stay mass of a rule `R` at a real order `β` is the sum of `Q(p|R)^β` over the stays `p` of `R`.
Let every production of every rule reachable from `s` carry at most one reference. The pressure from
`s` then lies between the least and the greatest logarithm of a powered stay mass over the
reachable rules.

The pressure is the logarithm of the spectral radius of the powered transfer matrix on the
reachable rules, and that radius is attained at one component. In the block of a component the row
sum of a rule is its powered stay mass, because a stay carries its one reference inside the
component. The spectral radius of a nonnegative block lies between its least and greatest row sums.

At the pricing output the powered stay mass splits as a factor of the rule times a sum over its
stays: `(Γ̄(R)/n_R)^β Σ_{p stay} (m_p/Γ̄(p))^β`.

## Main definitions

* `Skeleton.poweredStayMass` — the sum of the powered rows over the stays of a rule.

## Main results

* `Skeleton.pressure_eq_log_componentRadius_of_isPathClassFrom` — the pressure is the logarithm of
  the radius of the powered transfer matrix on the reachable rules, at every real order, where a
  cyclic component is reachable.
* `Skeleton.exists_poweredStayMass_bounds` — two rules of one reachable component whose powered stay
  masses bound the exponential of the pressure from below and from above, where a cyclic component
  is reachable.
* `Skeleton.iInf_log_poweredStayMass_le_pressure`,
  `Skeleton.pressure_le_iSup_log_poweredStayMass` — the bounds over all reachable rules.
* `Skeleton.PricedGrammar.poweredStayMass_output_eq` — the powered stay mass of a pricing output.

## Modeling decisions

* **The logarithm is taken in the extended reals**, with `log 0 = ⊥`: a reachable rule without a
  stay contributes `⊥` to the least value and nothing to the greatest. Where no cyclic component is
  reachable every reachable rule has no stay, and both bounds and the pressure are `⊥`.
* **Any strictly positive rows.** The bounds are stated for a table `Q` that need not be proper; the
  output of a priced grammar is one. Only the last theorem reads a pricing.
* **Every real order**, negative orders included. The identity of the pressure with the radius is
  `PathClassPressure.pressure_eq_log_componentRadius`, which asks a nonnegative order and a positive
  radius. It is read here at order one for the table of powered rows, and the radius is positive
  because a cyclic component is reachable.

## Scope

Skeletons with finitely many rules, all productive, under the one-reference hypothesis on the
reachable rules. The bounds are not claimed to be attained, and nothing is stated where a reachable
production carries two references. There the pressure and the logarithm of the radius can differ: at
the rows of a priced law and order one, on a strongly connected reach, the pressure is strictly
larger (`BranchingGap.log_componentRadius_lt_pressure`).

## Tags

skeleton, pressure, spectral radius, stay, row sum, path class, census
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The powered stay mass of a rule** `R` at a table `Q` and an order `β`: the sum of `Q(p|R)^β`
over the stays `p` of `R`, its productions that reference a rule of its own component. -/
noncomputable def poweredStayMass (Q : G.ProdFun) (β : ℝ) (R : V) : ℝ :=
  ∑ p ∈ stayFace G R, Q R p ^ β

/-- At nonnegative rows a powered stay mass is nonnegative. -/
theorem poweredStayMass_nonneg {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (β : ℝ) (R : V) :
    0 ≤ poweredStayMass Q β R :=
  Finset.sum_nonneg fun p _ => Real.rpow_nonneg (hQ R p) β

/-- Where every production of the rules reachable from `s` carries at most one reference, the row
sum of the mean matrix over a reachable rule's own component is the sum of its stays' entries. -/
theorem sum_component_meanMatrix_eq_sum_stayFace {W : G.ProdFun} {s R : V}
    (hpath : IsPathClassFrom G s) (hR : R ∈ Condensation.downClosure G s) :
    ∑ S ∈ component G R, G.meanMatrix W R S = ∑ p ∈ stayFace G R, W R p := by
  classical
  rw [sum_component_meanMatrix_eq, stayFace, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · have h1 := (isStay_iff_stayMult_pos G R p).1 h
    have h2 : stayMult G R p ≤ 1 :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (hpath R hR p)
    have h3 : stayMult G R p = 1 := by omega
    rw [h3, Nat.cast_one, mul_one]
  · rw [(isExit_iff_stayMult_eq_zero G R p).1 h, Nat.cast_zero, mul_zero]

/-- **The pressure is the logarithm of a spectral radius, at every real order**: where every
production of the rules reachable from `s` carries at most one reference and a cyclic component is
reachable, the powered transfer matrix has a positive radius on the reachable rules, and the
pressure from `s` is its logarithm. Here the skeleton is productive and the rows are strictly
positive. -/
theorem pressure_eq_log_componentRadius_of_isPathClassFrom (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s : V} (hpath : IsPathClassFrom G s) (hcyc : ¬ IsAcyclicBelow G s)
    (β : ℝ) : 0 < (G.poweredMatrix Q β).componentRadius (Condensation.downClosure G s) ∧
      G.pressure Q s β = ((Real.log ((G.poweredMatrix Q β).componentRadius
        (Condensation.downClosure G s)) : ℝ) : EReal) := by
  let W : G.ProdFun := fun R p => Q R p ^ β
  have hW : ∀ R p, 0 < W R p := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  have hWM : G.poweredMatrix W 1 = G.poweredMatrix Q β := by
    ext R S
    simp only [W, poweredMatrix_apply, Real.rpow_one]
  have hpos := PathClassPressure.componentRadius_pos_of_not_isAcyclicBelow hQ β hcyc
  refine ⟨hpos, ?_⟩
  rw [pressure_eq_pressure_rpow hQ s β, ← hWM]
  exact PathClassPressure.pressure_eq_log_componentRadius hprod hW zero_le_one hpath
    (by rw [hWM]; exact hpos)

/-- **The pressure lies between two powered stay masses of one component.** Where every production
of the rules reachable from `s` carries at most one reference and a cyclic component is reachable,
there are a reachable rule `R` and a rule `S` of its component, both with a positive powered stay
mass, such that the pressure from `s` is at least the logarithm of the first mass and at most the
logarithm of the second. Here the skeleton is productive and the rows are strictly positive. -/
theorem exists_poweredStayMass_bounds (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s : V} (hpath : IsPathClassFrom G s) (hcyc : ¬ IsAcyclicBelow G s)
    (β : ℝ) : ∃ R ∈ Condensation.downClosure G s, ∃ S ∈ component G R,
      0 < poweredStayMass Q β R ∧ 0 < poweredStayMass Q β S ∧
      ((Real.log (poweredStayMass Q β R) : ℝ) : EReal) ≤ G.pressure Q s β ∧
      G.pressure Q s β ≤ ((Real.log (poweredStayMass Q β S) : ℝ) : EReal) := by
  classical
  set D := Condensation.downClosure G s with hD
  let W : G.ProdFun := fun R p => Q R p ^ β
  have hW : ∀ R p, 0 < W R p := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  let M := G.meanMatrix W
  have hM : ∀ R S, 0 ≤ M R S := fun R S => by
    simp only [M, meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hW R p).le (Nat.cast_nonneg _)
  have hWM : G.poweredMatrix Q β = M := by
    ext R S
    simp only [M, W, poweredMatrix_apply, meanMatrix_apply]
  obtain ⟨hrad, hval⟩ :=
    pressure_eq_log_componentRadius_of_isPathClassFrom hprod hQ hpath hcyc β
  rw [hWM] at hrad hval
  have hclosed : ∀ R ∈ D, ∀ S, M R S ≠ 0 → S ∈ D := fun R hR S hS =>
    PathClassPressure.forwardClosed_downClosure Q β s R hR S
      (by rw [hWM]; exact lt_of_le_of_ne (hM R S) (Ne.symm hS))
  -- the block on the reachable rules is the mean matrix of the table cut to them
  let W' : G.ProdFun := fun R p => if R ∈ D then W R p else 0
  have hW' : ∀ R p, 0 ≤ W' R p := fun R p => by
    simp only [W']; split_ifs; exacts [(hW R p).le, le_rfl]
  have hent : ∀ R S, G.meanMatrix W' R S = if R ∈ D then M R S else 0 := by
    intro R S
    simp only [M, meanMatrix_apply, W']
    split_ifs with h
    · rfl
    · simp
  have hblock : M.blockOn ↑D = G.meanMatrix W' := by
    ext R S
    rw [hent, Matrix.blockOn]
    by_cases hR : R ∈ D
    · by_cases hS : S ∈ D
      · simp [hR, hS]
      · have : M R S = 0 := by by_contra h; exact hS (hclosed R hR S h)
        simp [hR, hS, this]
    · simp [hR]
  -- a component that attains the radius
  have : Nonempty V := ⟨s⟩
  obtain ⟨R₀, hR₀⟩ := exists_eq_ciSup_of_finite
    (f := fun R => (G.meanMatrix W').componentRadius (component G R))
  have hR₀' : (G.meanMatrix W').componentRadius (component G R₀) = M.componentRadius D := by
    rw [Matrix.componentRadius_eq M D, hblock,
      G.realRadius_meanMatrix_eq_iSup_componentRadius hW']
    exact hR₀
  have hM' : ∀ R S, 0 ≤ G.meanMatrix W' R S := fun R S => by
    rw [hent]; split_ifs; exacts [hM R S, le_rfl]
  have hne : (component G R₀).Nonempty := ⟨R₀, mem_component_self G R₀⟩
  have hmem : ∀ T ∈ component G R₀, T ∈ D → component G R₀ ⊆ D := by
    intro T hT hTD S hS
    have h1 : S ∈ component G T := by rwa [component_eq_of_mem G hT]
    rcases (mem_component_iff G T S).1 h1 with h | h
    · rw [h]; exact hTD
    · exact downClosure_subset_of_mem G hTD ((mem_downClosure G T S).2 (Or.inr h.1))
  have hsub : component G R₀ ⊆ D := by
    by_contra hcon
    have hout : ∀ T ∈ component G R₀, T ∉ D := fun T hT hTD => hcon (hmem T hT hTD)
    have h0 : (G.meanMatrix W').componentRadius (component G R₀) ≤ 0 :=
      Matrix.componentRadius_le_of_sum_comp_le hM' hne (u := fun _ => 1) (fun _ _ => one_pos)
        le_rfl fun T hT => by
          rw [zero_mul]
          refine (Finset.sum_eq_zero fun S _ => ?_).le
          rw [hent, if_neg (hout T hT), zero_mul]
    rw [hR₀'] at h0
    exact absurd hrad (not_lt.2 h0)
  -- its row sums are the powered stay masses
  have hrow : ∀ T ∈ component G R₀,
      ∑ S ∈ component G R₀, G.meanMatrix W' T S * (1 : ℝ) = poweredStayMass Q β T := by
    intro T hT
    have h1 := sum_component_meanMatrix_eq_sum_stayFace (W := W) hpath (hsub hT)
    rw [component_eq_of_mem G hT] at h1
    refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) h1
    rw [hent, if_pos (hsub hT), mul_one]
  have hnn : ∀ T, 0 ≤ poweredStayMass Q β T := poweredStayMass_nonneg (fun R p => (hQ R p).le) β
  obtain ⟨Rm, hRm, hmin⟩ := Finset.exists_min_image (component G R₀) (poweredStayMass Q β) hne
  obtain ⟨Rx, hRx, hmax⟩ := Finset.exists_max_image (component G R₀) (poweredStayMass Q β) hne
  have hlow : poweredStayMass Q β Rm ≤ M.componentRadius D := by
    rw [← hR₀']
    exact Matrix.le_componentRadius_of_le_sum_comp hM' hne (u := fun _ => 1)
      (fun _ _ => one_pos) (hnn Rm) fun T hT => by rw [hrow T hT, mul_one]; exact hmin T hT
  have hupp : M.componentRadius D ≤ poweredStayMass Q β Rx := by
    rw [← hR₀']
    exact Matrix.componentRadius_le_of_sum_comp_le hM' hne (u := fun _ => 1)
      (fun _ _ => one_pos) (hnn Rx) fun T hT => by rw [hrow T hT, mul_one]; exact hmax T hT
  -- every rule of that component has a stay
  have hposall : ∀ T ∈ component G R₀, 0 < poweredStayMass Q β T := by
    intro T hT
    refine lt_of_le_of_ne (hnn T) fun h0 => ?_
    have hempty : ∀ p, ¬ IsStay G T p := by
      intro p hp
      have := Finset.single_le_sum (f := fun p => Q T p ^ β) (fun q _ => (hW T q).le)
        ((mem_stayFace G T p).2 hp)
      exact absurd (hW T p) (not_lt.2 (this.trans h0.symm.le))
    have hcomp : component G R₀ = {T} := by
      rw [← component_eq_of_mem G hT]
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self G T, fun S hS => ?_⟩
      by_contra hST
      obtain ⟨U, hU, hUS⟩ := (Relation.TransGen.head'_iff.1
        (reach_of_mem_component_of_ne G (mem_component_self G T) hS (Ne.symm hST)))
      obtain ⟨p, hp⟩ := hU
      refine hempty p ⟨U, ?_, hp⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hUS with h | h
      · rw [← h]; exact hS
      · exact mem_component_of_reach_of_reach G (mem_component_self G T) hS
          (Relation.TransGen.single ⟨p, hp⟩) h
    have hRxT : Rx = T := by rw [hcomp] at hRx; exact Finset.mem_singleton.1 hRx
    rw [hRxT, ← h0] at hupp
    exact absurd hrad (not_lt.2 hupp)
  refine ⟨Rm, hsub hRm, Rx, by rwa [component_eq_of_mem G hRm], hposall Rm hRm, hposall Rx hRx,
    ?_, ?_⟩
  · rw [hval]; exact EReal.coe_le_coe_iff.2 (Real.log_le_log (hposall Rm hRm) hlow)
  · rw [hval]; exact EReal.coe_le_coe_iff.2 (Real.log_le_log hrad hupp)

/-- **The lower bound over the reachable rules**: where every production of the rules reachable from
`s` carries at most one reference, the least logarithm of a powered stay mass over them, with
`log 0 = ⊥`, is at most the pressure from `s`. Here the skeleton is productive and the rows are
strictly positive. -/
theorem iInf_log_poweredStayMass_le_pressure (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s : V} (hpath : IsPathClassFrom G s) (β : ℝ) :
    (⨅ R ∈ Condensation.downClosure G s, ENNReal.log (ENNReal.ofReal (poweredStayMass Q β R)))
      ≤ G.pressure Q s β := by
  by_cases hcyc : IsAcyclicBelow G s
  · have hs : s ∈ Condensation.downClosure G s := (mem_downClosure G s s).2 (Or.inl rfl)
    refine (iInf₂_le s hs).trans ?_
    have h0 : poweredStayMass Q β s = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨S, hS, hm⟩ := (mem_stayFace G s p).1 hp
      exfalso
      refine (isAcyclicComponent_iff_not_reach_self G s).1 (hcyc s hs) ?_
      rcases (mem_component_iff G s S).1 hS with h | h
      · subst h; exact Relation.TransGen.single ⟨p, hm⟩
      · exact h.1.trans h.2
    rw [h0, ENNReal.ofReal_zero, ENNReal.log_zero]
    exact bot_le
  · obtain ⟨R, hR, S, hS, h1, h2, h3, h4⟩ := exists_poweredStayMass_bounds hprod hQ hpath hcyc β
    refine (iInf₂_le R hR).trans ?_
    rw [ENNReal.log_ofReal_of_pos h1]
    exact h3

/-- **The upper bound over the reachable rules**: where every production of the rules reachable from
`s` carries at most one reference, the pressure from `s` is at most the greatest logarithm of a
powered stay mass over them, with `log 0 = ⊥`. Here the skeleton is productive and the rows are
strictly positive. -/
theorem pressure_le_iSup_log_poweredStayMass (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s : V} (hpath : IsPathClassFrom G s) (β : ℝ) :
    G.pressure Q s β ≤
      ⨆ R ∈ Condensation.downClosure G s, ENNReal.log (ENNReal.ofReal (poweredStayMass Q β R)) := by
  by_cases hcyc : IsAcyclicBelow G s
  · rw [pressure_eq_bot_of_isAcyclicBelow hQ ((absorbing_iff_productive G).2 hprod) hcyc β]
    exact bot_le
  · obtain ⟨R, hR, S, hS, h1, h2, h3, h4⟩ := exists_poweredStayMass_bounds hprod hQ hpath hcyc β
    have hSD : S ∈ Condensation.downClosure G s := by
      rcases (mem_component_iff G R S).1 hS with h | h
      · rw [h]; exact hR
      · exact downClosure_subset_of_mem G hR ((mem_downClosure G R S).2 (Or.inr h.1))
    refine le_trans ?_ (le_iSup₂ (f := fun R _ =>
      ENNReal.log (ENNReal.ofReal (poweredStayMass Q β R))) S hSD)
    rw [ENNReal.log_ofReal_of_pos h2]
    exact h4

/-- **The powered stay mass of a pricing output**: a factor of the rule, `(Γ̄(R)/n_R)^β`, times the
sum over its stays of `(m_p/Γ̄(p))^β`, the share over the solved charge through the production. -/
theorem PricedGrammar.poweredStayMass_output_eq (P : G.PricedGrammar) (β : ℝ) (R : V) :
    poweredStayMass P.output β R = (P.solvedCharge R / (G.n R : ℝ)) ^ β *
      ∑ p ∈ stayFace G R, (P.shares R p / P.prodSolvedCharge R p) ^ β := by
  rw [poweredStayMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := P.solvedCharge_pos R
  have h2 := P.isShareVector.1 R p
  have h3 : 0 < P.prodSolvedCharge R p :=
    prodCharge_pos_of_pos_charge P.charge_pos (fun S => (P.solvedCharge_pos S).le) p
  have h4 := Nat.cast_nonneg (α := ℝ) (G.n R)
  rw [← Real.mul_rpow (by positivity) (by positivity), P.output_eq_div]
  congr 1
  ring

end Skeleton

end PricedGrammars
