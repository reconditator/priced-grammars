/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.Census.GradedMass

/-!
# Two rigid cyclic components in series

The grammar `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` (start `A`) runs two one-rule cyclic components one
after the other: a derivation applies `A`'s stay `k` times, enters `B`, applies `B`'s stay `m` times
and stops, so it
has `k + m + 2` nodes. At the rows `(3/5, 2/5)` at both rules every derivation of size `n` has
the same mass `(3/5)^{n−2}(2/5)²`, and there are exactly `n − 1` of them: the census is linear in
the size. Both components are rigid, every completed return at either component turns at the
rate `ln(3/5)`, the pressure from `A` is `β ln(3/5)` at every real order `β`, and the order-one
gap is zero.

It inhabits the zero case of `Skeleton.orderOneGap_eq_zero_iff`: a reachable rigid component
turns at the rate `𝒫(1) = ln(3/5)`.

## Main definitions

* `RigidSeriesWitness.skeleton` — the grammar (`A = 0`, `B = 1`; production `0` is the stay,
  production `1` the exit, which at `A` enters `B`).
* `RigidSeriesWitness.chainB m`, `RigidSeriesWitness.derivA k m` — the derivation of `B` applying
  its stay `m` times, and the derivation of `A` applying its stay `k` times before entering it.

## Main results

* `RigidSeriesWitness.exists_eq_derivA`, `RigidSeriesWitness.derivA_injective` — the derivations
  of `A` are exactly the `derivA k m`, each pair once.
* `RigidSeriesWitness.ncard_setOf_nodeCount_eq` — size `n` has `n − 1` derivations from `A`.
* `RigidSeriesWitness.prob_eq` — at the rows `(3/5, 2/5)` at both rules, a derivation of size
  `n` has mass `(3/5)^{n−2}(2/5)²`.
* `RigidSeriesWitness.cycComponents_eq`, `RigidSeriesWitness.isRigid` — the cyclic components are
  `{A}` and `{B}`, and both are rigid.
* `RigidSeriesWitness.log_nodeProd_div_size` — at rows with stay output `3/5` at both rules,
  every completed return of positive size at either component has own factor `(3/5)^size`, so the
  logarithm of its own factor over its size is `ln(3/5)`.
* `RigidSeriesWitness.pressure_zero_eq`, `RigidSeriesWitness.orderOneGap_zero_eq` — at the rows
  `(3/5, 2/5)` the pressure from `A` is `β ln(3/5)` at every real `β` and the order-one gap is
  `0`.
* `RigidSeriesWitness.rigid_series_witness` — at the rows `(3/5, 2/5)` at both rules, together: both
  components are rigid, the rate of the completed returns, the zero gap, and the count and the mass
  of the derivations of each size.

## Modeling decisions

* **The rows are read, not built.** Every statement takes rows `P` as given by their values;
  nothing here forms or edits a law. That these rows are a pricing output (they are proper,
  strictly positive and subcritical) is not proved in this module.
* **Sizes count nodes.** The size of a derivation is `DerivationLaw.nodeCount`, the
  start node counted; the count of a size is `Set.ncard` of its stratum, `n − 1` in `ℕ`
  (so `0` below `2`).
* **The rate of a return** is the logarithm of its own factor
  (`BlockLift.Fragment.nodeProd`) divided by its size (`CompletedReturn.size`). Since no rule is
  terminal, a completed return has no hanging subtree, and its path stays at its rule, so it is
  the rule's stay applied once per node.

## Scope

One witness grammar at one pair of rows: the count, the classification of derivations and the
rigidity hold for the skeleton alone; the masses, the rates, the pressure and the gap are proved
only at stay output `3/5` (the rate clause needs only the stay outputs). Nothing here states
the general zero-gap criterion, nor any illustration for three or more cyclic components in series.

## Tags

witness, rigid component, cyclic components in series, order-one gap, pressure, census
-/

@[expose] public section

open Filter

open scoped ENNReal

namespace PricedGrammars

namespace RigidSeriesWitness

open Skeleton DerivationLaw Condensation

/-- **The rigid-series grammar**, two cyclic components in series: rules `A = 0`, `B = 1`; `A → x⟨A⟩
| ⟨B⟩`, `B → x⟨B⟩ | e` (productions `0`, `1` in the order written; terminals are not modelled). -/
abbrev skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p.val = 0 ∧ S = R) ∨ (R = 0 ∧ p.val = 1 ∧ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-! ### The productions -/

/-- The stay of a rule references the rule once. Here the grammar is `RigidSeriesWitness.skeleton`.
-/
theorem mult_stay_self (R : Fin 2) : skeleton.mult R 0 R = 1 := by
  simp

/-- The stay of a rule references nothing else. Here the grammar is `RigidSeriesWitness.skeleton`.
-/
theorem mult_stay_ne {R : Fin 2} (U : Fin 2) (hU : U ≠ R) : skeleton.mult R 0 U = 0 := by
  simp [hU]

/-- The exit of `A` references nothing but `B`. Here the grammar is `RigidSeriesWitness.skeleton`.
-/
theorem mult_enter_ne (U : Fin 2) (hU : U ≠ 1) : skeleton.mult 0 1 U = 0 := by
  fin_cases U <;> simp_all

/-! ### The derivations -/

/-- **The derivation of `B` applying its stay `m` times**, then leaving by `e`. Here the grammar is
`RigidSeriesWitness.skeleton`. -/
def chainB : ℕ → skeleton.Derivation 1
  | 0 => childlessDeriv (1 : Fin 2) (by decide : ∀ U, skeleton.mult 1 1 U = 0)
  | m + 1 => singleChildDeriv (S := 1) (0 : Fin 2) mult_stay_ne (chainB m)

/-- **The derivation of `A` applying its stay `k` times**, then entering `B`, which applies its stay
`m` times. Here the grammar is `RigidSeriesWitness.skeleton`. -/
def derivA : ℕ → ℕ → skeleton.Derivation 0
  | 0, m => singleChildDeriv (S := 1) (1 : Fin 2) mult_enter_ne (chainB m)
  | k + 1, m => singleChildDeriv (S := 0) (0 : Fin 2) mult_stay_ne (derivA k m)

theorem nodeCount_chainB : ∀ m, nodeCount (chainB m) = m + 1
  | 0 => nodeCount_childlessDeriv _ _
  | m + 1 => by
    rw [chainB, nodeCount_singleChildDeriv _ _ (mult_stay_self 1), nodeCount_chainB m]
    ring

theorem prob_chainB (Q : skeleton.ProdFun) : ∀ m, (chainB m).prob Q = Q 1 0 ^ m * Q 1 1
  | 0 => by rw [chainB, prob_childlessDeriv, pow_zero, one_mul]
  | m + 1 => by
    rw [chainB, prob_singleChildDeriv _ _ _ (mult_stay_self 1), prob_chainB Q m]
    ring

theorem nodeCount_derivA (m : ℕ) : ∀ k, nodeCount (derivA k m) = k + m + 2
  | 0 => by
    rw [derivA, nodeCount_singleChildDeriv _ _ (by decide : skeleton.mult 0 1 1 = 1),
      nodeCount_chainB]
    ring
  | k + 1 => by
    rw [derivA, nodeCount_singleChildDeriv _ _ (mult_stay_self 0), nodeCount_derivA m k]
    ring

theorem prob_derivA (Q : skeleton.ProdFun) (m : ℕ) :
    ∀ k, (derivA k m).prob Q = Q 0 0 ^ k * Q 0 1 * (Q 1 0 ^ m * Q 1 1)
  | 0 => by
    rw [derivA, prob_singleChildDeriv _ _ _ (by decide : skeleton.mult 0 1 1 = 1), prob_chainB]
    ring
  | k + 1 => by
    rw [derivA, prob_singleChildDeriv _ _ _ (mult_stay_self 0), prob_derivA Q m k]
    ring

/-- **Every derivation of `B` applies its stay some number of times.** Here the grammar is
`RigidSeriesWitness.skeleton`. -/
theorem eq_chainB (τ : skeleton.Derivation 1) : τ = chainB (nodeCount τ - 1) := by
  induction hn : nodeCount τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    cases τ with
    | node p ch =>
      obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 1) (S := 1) (0 : Fin 2)
          mult_stay_ne (mult_stay_self 1) ch] at hn ⊢
        rw [nodeCount_singleChildDeriv _ _ (mult_stay_self 1)] at hn
        have h1 := one_le_nodeCount (G := skeleton)
          (ch 1 ⟨0, by decide⟩)
        have hc := ih _ (by omega) (ch 1 ⟨0, by decide⟩) rfl
        rw [show n - 1 = (nodeCount (ch 1 ⟨0, by decide⟩) - 1) + 1 by omega]
        exact congrArg _ hc
      · rw [node_eq_childlessDeriv (G := skeleton) (R := 1) (1 : Fin 2)
          (by decide : ∀ U, skeleton.mult 1 1 U = 0) ch] at hn ⊢
        rw [nodeCount_childlessDeriv] at hn
        subst hn
        rfl

/-- **Every derivation of `A` is `x^k ⟨B⟩` with `B` applying its stay `m` times.** Here the grammar
is `RigidSeriesWitness.skeleton`. -/
theorem exists_eq_derivA (τ : skeleton.Derivation 0) : ∃ k m, τ = derivA k m := by
  induction hn : nodeCount τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    cases τ with
    | node p ch =>
      obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 0) (S := 0) (0 : Fin 2)
          mult_stay_ne (mult_stay_self 0) ch] at hn ⊢
        rw [nodeCount_singleChildDeriv _ _ (mult_stay_self 0)] at hn
        obtain ⟨k, m, hkm⟩ := ih _ (by omega) (ch 0 ⟨0, by decide⟩) rfl
        exact ⟨k + 1, m, by rw [derivA, ← hkm]⟩
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 0) (S := 1) (1 : Fin 2)
          mult_enter_ne (by decide : skeleton.mult 0 1 1 = 1) ch]
        exact ⟨0, _, by rw [derivA, ← eq_chainB]⟩

/-- **The pair of stay counts is read off the derivation.** Here the grammar is
`RigidSeriesWitness.skeleton`. -/
theorem derivA_injective {k m k' m' : ℕ} (h : derivA k m = derivA k' m') : k = k' ∧ m = m' := by
  have hn := congrArg nodeCount h
  rw [nodeCount_derivA, nodeCount_derivA] at hn
  have hp := congrArg (Derivation.prob (G := skeleton)
    (fun (R : Fin 2) (p : Fin 2) => if R = 0 ∧ p.val = 0 then (2 : ℝ) else 1)) h
  simp only [prob_derivA] at hp
  norm_num at hp
  exact ⟨hp, by omega⟩

/-- The derivations of `A` of size `n` are the pairs of stay counts adding to `n − 2`. Here the
grammar is `RigidSeriesWitness.skeleton`. -/
theorem setOf_nodeCount_eq (n : ℕ) :
    {τ : skeleton.Derivation 0 | nodeCount τ = n} =
      (fun q : ℕ × ℕ => derivA q.1 q.2) '' {q | q.1 + q.2 + 2 = n} := by
  ext τ
  constructor
  · intro hτ
    obtain ⟨k, m, rfl⟩ := exists_eq_derivA τ
    exact ⟨(k, m), by rw [← hτ, nodeCount_derivA]; rfl, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (nodeCount_derivA _ _).trans hq

/-- **Size `n` has exactly `n − 1` derivations from `A`** (none below `2`). Here the grammar is
`RigidSeriesWitness.skeleton`. -/
theorem ncard_setOf_nodeCount_eq (n : ℕ) :
    {τ : skeleton.Derivation 0 | nodeCount τ = n}.ncard = n - 1 := by
  rw [setOf_nodeCount_eq, Set.ncard_image_of_injective _ fun q q' h => by
    obtain ⟨h1, h2⟩ := derivA_injective h
    exact Prod.ext h1 h2]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [show {q : ℕ × ℕ | q.1 + q.2 + 2 = n} = ∅ by ext q; simp; omega, Set.ncard_empty]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    rw [show {q : ℕ × ℕ | q.1 + q.2 + 2 = j + 2} = ↑(Finset.HasAntidiagonal.antidiagonal j) by
      ext q; simp [Finset.HasAntidiagonal.mem_antidiagonal],
      Set.ncard_coe_finset, Finset.Nat.card_antidiagonal]
    rfl

/-- **Every derivation of `A` of size `n` has mass `(3/5)^{n−2}(2/5)²`** at the rows `(3/5, 2/5)` at
both rules. Here the grammar is `RigidSeriesWitness.skeleton`. -/
theorem prob_eq {P : skeleton.ProdFun}
    (hA : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 5 else 2 / 5)
    (hB : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then 3 / 5 else 2 / 5)
    (τ : skeleton.Derivation 0) :
    τ.prob P = (3 / 5) ^ (nodeCount τ - 2) * (2 / 5) ^ 2 := by
  obtain ⟨k, m, rfl⟩ := exists_eq_derivA τ
  rw [prob_derivA, nodeCount_derivA, hA, hA, hB, hB, show k + m + 2 - 2 = k + m by omega, pow_add]
  norm_num
  ring

/-! ### The two components -/

/-- `B` references only itself, so it reaches only itself. Here the grammar is
`RigidSeriesWitness.skeleton`. -/
theorem reach_one {S : Fin 2} (h : Condensation.ReachByStep skeleton 1 S) : S = 1 := by
  induction h with
  | single hrs =>
    obtain ⟨p, hp⟩ := hrs
    by_contra hne
    fin_cases p
    · exact hp (mult_stay_ne _ hne)
    · exact hp ((by decide : ∀ U, skeleton.mult 1 1 U = 0) _)
  | tail _ hts ih =>
    subst ih
    obtain ⟨p, hp⟩ := hts
    by_contra hne
    fin_cases p
    · exact hp (mult_stay_ne _ hne)
    · exact hp ((by decide : ∀ U, skeleton.mult 1 1 U = 0) _)

/-- The component of each rule is the rule alone: `A` reaches `B`, which never reaches back. Here
the grammar is `RigidSeriesWitness.skeleton`. -/
theorem component_eq (R : Fin 2) : component skeleton R = {R} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun S hS => ?_⟩
  rcases (mem_component_iff _ _ _).1 hS with h | ⟨h1, h2⟩
  · exact h
  · fin_cases R <;> fin_cases S
    · rfl
    · exact absurd (reach_one h2) (by decide)
    · exact absurd (reach_one h1) (by decide)
    · rfl

/-- Each rule's component is cyclic: its stay references it. Here the grammar is
`RigidSeriesWitness.skeleton`. -/
theorem not_isAcyclicComponent (R : Fin 2) : ¬ IsAcyclicComponent skeleton R :=
  fun h => h.2 ⟨0, by rw [mult_stay_self]; decide⟩

/-- **The cyclic components are `{A}` and `{B}`.** Here the grammar is
`RigidSeriesWitness.skeleton`. -/
theorem cycComponents_eq : cycComponents skeleton = {{0}, {1}} := by
  ext C
  rw [mem_cycComponents, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    fin_cases R
    · exact Or.inl (component_eq 0)
    · exact Or.inr (component_eq 1)
  · rintro (rfl | rfl)
    · exact ⟨0, not_isAcyclicComponent 0, component_eq 0⟩
    · exact ⟨1, not_isAcyclicComponent 1, component_eq 1⟩

/-- A rule's one stay is its production `0`. Here the grammar is `RigidSeriesWitness.skeleton`. -/
theorem isStay_iff (R : Fin 2) (p : skeleton.Production R) : IsStay skeleton R p ↔ p = 0 := by
  constructor
  · rintro ⟨S, hS, hm⟩
    rw [component_eq, Finset.mem_singleton] at hS
    subst hS
    by_contra hp
    obtain rfl : p = 1 := by
      have := p.isLt
      exact Fin.ext (by have : p.val ≠ 0 := fun h => hp (Fin.ext h); omega)
    exact hm (by fin_cases S <;> decide)
  · rintro rfl
    exact ⟨R, mem_component_self _ _, by rw [mult_stay_self]; decide⟩

/-- **Each component is rigid**: it is cyclic and linear, with one stay, which references nothing
outside the component. Here the grammar is `RigidSeriesWitness.skeleton`. -/
theorem isRigid (R : Fin 2) : IsRigid skeleton {R} := by
  refine ⟨by rw [cycComponents_eq]; fin_cases R <;> simp, fun T hT => ?_, fun T hT => ?_,
    fun T hT p hp S hS hm => ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hT
    refine ⟨not_isAcyclicComponent T, fun S hS p => ?_⟩
    rw [component_eq, Finset.mem_singleton] at hS
    subst hS
    rw [stayMult, component_eq, Finset.sum_singleton]
    change (if _ then 1 else 0) ≤ 1
    split_ifs <;> norm_num
  · exact ⟨0, (isStay_iff T 0).2 rfl, fun p hp => (isStay_iff T p).1 hp⟩
  · obtain rfl := Finset.mem_singleton.1 hT
    rw [(isStay_iff T p).1 hp, mult_stay_ne S fun h => hS (Finset.mem_singleton.2 h)] at hm
    exact absurd rfl hm

/-! ### The completed returns -/

/-- **A fragment whose path to an `S`-hole stays at `S` is the stay of `S` applied once per node**:
its own factor is the stay row `3/5` to the power of its order. Here the grammar is
`RigidSeriesWitness.skeleton` and both stay outputs are `3/5`. -/
theorem nodeProd_eq_pow {P : skeleton.ProdFun} (hP : ∀ R : Fin 2, P R 0 = 3 / 5) :
    ∀ {T : Fin 2} (β : BlockLift.Fragment skeleton T) {S : Fin 2} (s : β.Hole S),
      (∀ U ∈ β.pathRules s, U = S) → β.nodeProd P = (3 / 5) ^ β.order := by
  intro T β
  induction β with
  | hole R => intro _ _ _; simp
  | @node T p ch ih =>
    intro S s hpath
    obtain ⟨T', i, s'⟩ := s
    replace hpath : ∀ U ∈ T :: (ch T' i).pathRules s', U = S := hpath
    have hT' : T' = T := (hpath T'
      (List.mem_cons_of_mem _ (BlockLift.Fragment.root_mem_pathRules _ _))).trans
      (hpath T List.mem_cons_self).symm
    obtain rfl : p = 0 := by
      by_contra hp
      have hm : skeleton.mult T p T' = 0 := by
        rw [hT']
        change (if _ then 1 else 0) = 0
        rw [if_neg]
        rintro (⟨h, -⟩ | ⟨h1, -, h2⟩)
        · exact hp (Fin.ext h)
        · exact absurd (h1.symm.trans h2) (by decide)
      exact absurd i.isLt (by omega)
    have hne : ∀ S, S ≠ T' → skeleton.mult T 0 S = 0 := fun S hS =>
      mult_stay_ne S fun h => hS (h.trans hT'.symm)
    have hone : skeleton.mult T 0 T' = 1 := by rw [hT']; exact mult_stay_self T
    have hchild := ih T' i s' fun U hU => hpath U (List.mem_cons_of_mem _ hU)
    have hj : ∀ j : Fin (skeleton.mult T 0 T'), j = i := fun j =>
      Fin.ext (by have := j.isLt; have := i.isLt; omega)
    have hsingle : ∀ (f : ∀ S, Fin (skeleton.mult T 0 S) → ℝ),
        ∏ S, ∏ j, f S j = f T' i := fun f => by
      rw [Fintype.prod_eq_single T' fun S hS => Finset.prod_eq_one fun j _ =>
        absurd j.isLt (by have := hne S hS; omega)]
      exact Fintype.prod_eq_single i fun j hj' => absurd (hj j) hj'
    have hsum : ∑ S, ∑ j, (ch S j).order = (ch T' i).order := by
      rw [Fintype.sum_eq_single T' fun S hS => Finset.sum_eq_zero fun j _ =>
        absurd j.isLt (by have := hne S hS; omega)]
      exact Fintype.sum_eq_single i fun j hj' => absurd (hj j) hj'
    rw [BlockLift.Fragment.nodeProd_node, hsingle fun S j => (ch S j).nodeProd P, hchild,
      BlockLift.Fragment.order_node, hsum, hP, pow_add, pow_one, mul_comm]

/-- **Every completed return of positive size at a component turns at the rate `ln(3/5)`**: its own
factor over its size, in logarithm. Here the grammar is `RigidSeriesWitness.skeleton` and both stay
outputs are `3/5`. -/
theorem log_nodeProd_div_size {P : skeleton.ProdFun} (hP : ∀ R : Fin 2, P R 0 = 3 / 5)
    {R : Fin 2} (ρ : skeleton.CompletedReturn {R} R) (hρ : 0 < ρ.size) :
    Real.log (BlockLift.Fragment.nodeProd P ρ.toFragment) / ρ.size = Real.log (3 / 5) := by
  rw [nodeProd_eq_pow hP ρ.toFragment ρ.targetHole fun U hU => Finset.mem_singleton.1
    (ρ.path_mem U hU), Real.log_pow]
  change (ρ.size : ℝ) * _ / ρ.size = _
  have : (ρ.size : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  field_simp

/-! ### The strata, the pressure and the gap -/

section Rows

variable {P : skeleton.ProdFun}
  (hA : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 5 else 2 / 5)
  (hB : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then 3 / 5 else 2 / 5)

include hA hB in
/-- **The stratum sum from `A` at size `n` and order `β`** is `n − 1` times the `β`-th power of the
mass `(3/5)^{n−2}(2/5)²`. Here the grammar is `RigidSeriesWitness.skeleton` at the rows `(3/5, 2/5)`
at both rules. -/
theorem strataSum_zero_eq (n : ℕ) (β : ℝ) :
    skeleton.strataSum P 0 n β =
      ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((3 / 5) ^ (n - 2) * (2 / 5) ^ 2) ^ β := by
  set s := {τ : skeleton.Derivation 0 | nodeCount τ = n}
  have hs : s.Finite := Set.finite_coe_iff.1 (Skeleton.finite_fiber_nodeCount skeleton n)
  rw [strataSum_eq]
  have h : ∀ τ : skeleton.Derivation 0,
      (if nodeCount τ = n then ENNReal.ofReal (τ.prob P) ^ β else 0) =
        s.indicator (fun _ => ENNReal.ofReal ((3 / 5) ^ (n - 2) * (2 / 5) ^ 2) ^ β) τ :=
    fun τ => by
      by_cases hτ : nodeCount τ = n
      · rw [if_pos hτ, Set.indicator_of_mem (show τ ∈ s from hτ), prob_eq hA hB, hτ]
      · rw [if_neg hτ, Set.indicator_of_notMem (show τ ∉ s from hτ)]
  simp_rw [h]
  rw [← tsum_subtype, ENNReal.tsum_set_const, ← hs.cast_ncard_eq, ncard_setOf_nodeCount_eq]
  rfl

include hA hB in
/-- **The pressure from `A` is `β ln(3/5)`** at every real order: the count of a size is polynomial
and every derivation of a size has the same mass. Here the grammar is `RigidSeriesWitness.skeleton`
at the rows `(3/5, 2/5)` at both rules. -/
theorem pressure_zero_eq (β : ℝ) :
    skeleton.pressure P 0 β = ((β * Real.log (3 / 5) : ℝ) : EReal) := by
  set c : ℝ≥0∞ := ENNReal.ofReal ((3 / 5 : ℝ) ^ β) with hc
  set D : ℝ≥0∞ := ENNReal.ofReal (((2 / 5 : ℝ) ^ 2) ^ β) with hD
  have hc0 : c ≠ 0 := by rw [hc]; exact ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD0 : D ≠ 0 := by rw [hD]; exact ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  have hDt : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc0
  have hc2t : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hct
  set K : ℝ≥0∞ := (c ^ 2)⁻¹ * D with hK
  have hK0 : K ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 hc2t) hD0
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc2) hDt
  have hform : (fun n => skeleton.strataSum P 0 n β) =
      fun n => (((n - 1 : ℕ) : ℝ≥0∞) * K) * c ^ n := by
    funext n
    rw [strataSum_zero_eq hA hB]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [show n - 1 = 0 by omega]
      simp
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      have hx : ENNReal.ofReal ((3 / 5) ^ (j + 2 - 2) * (2 / 5) ^ 2) ^ β = c ^ j * D := by
        rw [show j + 2 - 2 = j by omega, ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity)]
      rw [hx, hK, pow_add]
      calc ((j + 2 - 1 : ℕ) : ℝ≥0∞) * (c ^ j * D)
          = ((j + 2 - 1 : ℕ) : ℝ≥0∞) * (c ^ j * D) * ((c ^ 2)⁻¹ * c ^ 2) := by
            rw [ENNReal.inv_mul_cancel hc2 hc2t, mul_one]
        _ = _ := by ring
  have hpoly : ExpGrowth.expGrowthSup (fun n => ((n - 1 : ℕ) : ℝ≥0∞) * K) = 0 := by
    refine le_antisymm (PolynomialExpGrowth.expGrowthSup_le_zero_of_le_poly hKt 1
      fun n => ?_) ?_
    · rw [pow_one, mul_comm]
      gcongr
      exact_mod_cast (by omega : n - 1 ≤ n + 1)
    · rw [← ExpGrowth.expGrowthSup_const hK0 hKt]
      refine ExpGrowth.expGrowthSup_eventually_monotone ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact le_mul_of_one_le_left zero_le (by exact_mod_cast (by omega : 1 ≤ n - 1))
  rw [pressure_eq, hform, ExpGrowth.expGrowthSup_mul_pow hc0 hct, hpoly, add_zero, hc,
    ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num)]

include hA hB in
/-- **The order-one gap from `A` is zero.** Here the grammar is `RigidSeriesWitness.skeleton` at the
rows `(3/5, 2/5)` at both rules. -/
theorem orderOneGap_zero_eq : skeleton.orderOneGap P 0 = 0 := by
  have h := orderOneGap_eq_of_pressure_eq_max (G := skeleton) (Q := P) (s := 0)
    (a := 3 / 5) (c := 0) (d := 3 / 5) fun β => by
      rw [pressure_zero_eq hA hB, zero_add, max_self]
  rw [h, zero_add, max_self, sub_self]

end Rows

/-- **Two rigid cyclic components in series tie, and no derivation is heavy.** On
`RigidSeriesWitness.skeleton`, that is `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` at the rows `(3/5, 2/5)` at
both rules: both cyclic components are rigid, every completed return of positive size at either
component turns at the rate `ln(3/5)` (the logarithm of its own factor over its size), the order-one
gap from `A` is zero, and size `n` has exactly `n − 1` derivations from `A`, each of mass
`(3/5)^{n−2}(2/5)²`. -/
theorem rigid_series_witness :
    ∀ P : skeleton.ProdFun,
      (∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 5 else 2 / 5) →
      (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then 3 / 5 else 2 / 5) →
      IsRigid skeleton {0} ∧ IsRigid skeleton {1} ∧
      (∀ R : Fin 2, ∀ ρ : skeleton.CompletedReturn {R} R, 0 < ρ.size →
        Real.log (BlockLift.Fragment.nodeProd P ρ.toFragment) / ρ.size = Real.log (3 / 5)) ∧
      skeleton.orderOneGap P 0 = 0 ∧
      ∀ n : ℕ,
        {τ : skeleton.Derivation 0 | nodeCount τ = n}.ncard = n - 1 ∧
          ∀ τ : skeleton.Derivation 0, nodeCount τ = n →
            Derivation.prob P τ = (3 / 5) ^ (n - 2) * (2 / 5) ^ 2 := by
  intro P hA hB
  have hP : ∀ R : Fin 2, P R 0 = 3 / 5 := fun R => by
    fin_cases R
    · exact (hA 0).trans (if_pos rfl)
    · exact (hB 0).trans (if_pos rfl)
  exact ⟨isRigid 0, isRigid 1, fun R ρ hρ => log_nodeProd_div_size hP ρ hρ,
    orderOneGap_zero_eq hA hB, fun n => ⟨ncard_setOf_nodeCount_eq n, fun τ hτ => by
      rw [prob_eq hA hB, hτ]⟩⟩

end RigidSeriesWitness

end PricedGrammars
