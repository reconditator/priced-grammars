/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.Census.DerivationDoubling
public import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.DerivationLaw.Census.RigidCensusPolynomial
import PricedGrammars.DerivationLaw.Census.RigidDiscoveryExponent
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.DerivationNodes
import PricedGrammars.Sweep.StageDrawRepeats

/-!
# The census of a start by the shape of the components it reaches: exponential growth off rigid
  components, logarithmic discovery on a rigid reach

On a productive grammar, whether the derivations of a start rule are exponentially or polynomially
many is decided by the shape of the cyclic components the start reaches, and by nothing else. A
cyclic component is **rigid** when it is linear, each of its rules carries exactly one staying
production, and every rule outside the component referenced by a stay has exactly one derivation:
then going round the component offers no choice at all. The census of the start grows exponentially
exactly when some cyclic component reached from the start is not rigid — in particular whenever a
branching component is reached, whenever a reached component has a rule with two stays, and whenever
a stay of a reached component references a rule with two derivations.

**Off rigid components.** A cyclic component fails to be rigid in one of three ways: some production
of one of its rules keeps two reference occurrences inside the component; some rule of the
component carries two staying productions; or a staying production references, outside the
component, a rule with two derivations. Each of the three is a fork on a return to the rule — two
ways of going round the component once — and such a fork doubles the derivations at every turn. The
module turns each of the three into a doubling pair at a rule of the component, carries the doubling
to the start by grafting along a reference path, and reads off that the census of the start grows
exponentially.

**On a rigid reach.** When every reached cyclic component is rigid the count is polynomial, of
degree the node count of a condensation tree, the discovery exponent is zero, and the expected
number of distinct derivations among `N` independent draws is `O((log N)^K)`, with `K = Σ_{j ≤
h} b^j`, `h` the condensation height and `b` the largest number of references of a production:
discovery is logarithmic. That expected number is the occupancy total `Σ_τ (1 - (1 - p_τ)^N)`. Each
term is at most one and at most `N·p_τ`, so cutting the derivations at a size `T` bounds the total
by the number of derivations of size at most `T` plus `N` times the mass carried by the larger ones.
On a rigid reach the first is polynomial in `T` and the second is exponentially small in `T`, so
taking `T` proportional to `log N` makes the second bounded and leaves a power of `log N`.

## Main results

Exponential growth off rigid components (productive grammar):

* `CensusShape.graft_injective` — grafting a derivation into a production is injective
  in the derivation grafted.
* `CensusShape.exists_inj_lift` — a reference path carries the derivations of its end
  injectively into the derivations of its start, growing them by at least nothing and at most a
  pad fixed by the path.
* `CensusShape.nonempty_doubling_of_ref`,
  `CensusShape.nonempty_doubling_of_ne_production` — the two doubling pairs: a spare
  reference occurrence carrying two different derivations, and two different staying
  productions.
* `CensusShape.exists_doubling_of_not_isRigid` — every failure of rigidity produces a
  doubling pair at a rule of the component.
* `CensusShape.zero_lt_expGrowthSup_of_not_isRigid`,
  `CensusShape.zero_lt_censusGrowth_of_not_isRigid` — a reachable cyclic component that is
  not rigid makes the census of the start grow exponentially.
* `Skeleton.exists_exactCount_ge_of_not_isRigid` — on such a reach, for every `X ≥ 1` some
  size `n ≤ a ln X + b` carries at least `X` derivations from the start.

Logarithmic discovery on a rigid reach (proper subcritical rows, independent draws):

* `CensusShape.lintegral_distinctCount_le` — the cut: the expected distinct count of `N` draws is at
  most the number of derivations of size at most the budget `T`, plus `N·e^(−tT)` times the
  exponential moment of the size at `t`.
* `CensusShape.integral_distinctCountUpto_le` — the same read on the infinite product,
  under a finite exponential moment of the size and a size budget `T` with `N·e^{−tT} ≤ 1`.
* `CensusShape.isBigO_integral_distinctCountUpto` — the rate: on a productive
  skeleton, with every reachable cyclic component rigid, the expected
  distinct count is `O((log N)^K)`.

The dichotomy (productive):

* `CensusShapeTheory.zero_lt_censusGrowth_iff` — the census growth rate is positive exactly
  when a reachable cyclic component is not rigid.
* `CensusShapeTheory.zero_lt_censusGrowth_of_isBranchingComponent`,
  `CensusShapeTheory.zero_lt_censusGrowth_of_two_stays`,
  `CensusShapeTheory.zero_lt_censusGrowth_of_exit_two_derivations` — the three named sufficient
  conditions.
* `CensusShapeTheory.discoveryExponent_eq_zero_of_forall_isRigid` — on a rigid reach, at a priced
  law, the discovery exponent vanishes (the polynomial census bound is
  `RigidCensusPolynomial.census_le_pow`, the logarithmic discovery rate
  `CensusShape.isBigO_integral_distinctCountUpto`).
* `CensusShapeTheory.zero_lt_censusGrowth_of_exists_isBranchingComponent`,
  `CensusShapeTheory.zero_lt_censusGrowth_of_exists_two_stays`,
  `CensusShapeTheory.zero_lt_censusGrowth_of_exists_exit_two_derivations` — the three sufficient
  conditions for a positive growth rate, each stated as an existence below the start.
* `CensusShape.isBigO_integral_distinctCountUpto_of_isDrawnRows` — the polylogarithmic discovery
  count on a reach whose cyclic components are rigid, at priced rows.

## Modeling decisions

* **Rigidity is a property of the component, not of the start.** The dichotomy quantifies over the
  cyclic components the start reaches; a component outside the reach is not constrained, and a
  component is reached as soon as one of its rules is.
* **The census growth rate is the growth rate of the exact counts.** That identification is another
  module's lemma (`CensusShapeTheory.censusGrowth_eq_expGrowthSup` of `DerivationSizeCount`),
  used here.
* **The three readings are consequences, not cases.** Each of the three named conditions is shown
  to make the component it names non-rigid, so all three follow from the dichotomy.
* **Returns are built by grafting, never by naming a cycle.** A derivation of a rule of the
  component is carried round the component by applying the production and grafting along a reference
  path back to the rule; no normal form of the component, and no cycle of the dependency graph as a
  list, is ever formed.
* **The two ways round differ at a named reference.** In two of the three failures the two maps
  apply the same production and differ at a reference the return does not use; in the third they
  apply different productions. Either way the difference is visible in the root of the derivation,
  so the two images are disjoint outright.
* **Productivity supplies the filling.** The unused references of a grafted production are filled
  from a derivation of every rule, which is exactly what productivity gives.
* **The cut is at a size, not at a likelihood.** The two halves of the estimate are the count of
  small derivations and the mass of large ones, both of which the rigid reach controls directly;
  no ordering of the derivations by likelihood is formed. The bound of an occupancy term by `N`
  times its atom is another module's lemma (`Occupancy.DrawFamily.one_sub_one_sub_pow_le` of
  `StageDrawRepeats`).
* **The tail is paid by the exponential moment.** The mass past size `T` is bounded by Markov's
  inequality against `e^{t·size}`, whose total is finite at some positive `t`.
* **The derivations within the budget are counted once.** The cut estimate reads their number as
  one set, so the exponent of the discovery rate is that of the polynomial bound on the count.
* **The degenerate arm asks nothing of the law beyond the setting of each statement.** On a
  productive skeleton, with every reachable cyclic component
  rigid, the polynomial bound holds at every row assignment, the discovery exponent vanishes at
  every proper priced law, and the discovery rate holds at every proper subcritical law and at
  every proper priced law.

## Scope

* The growth rate is decided only qualitatively: positive or not. Its value is not computed; the
  count at one logarithmic size is a lower bound, and nothing is claimed about the sharpness of
  the positive lower bound the doubling produces in terms of the pad of the return path.
* The three failures of rigidity are treated separately; no claim is made that they are mutually
  exclusive.
* The polynomial bound is crude, and the logarithmic discovery rate is only an upper bound on the
  expected distinct count: no matching lower bound and no almost sure statement is claimed. The
  stated power of the logarithm is read from `h` and `b` alone, and the constant is crude.
* The draws are independent and identically distributed from one start rule. Nothing is claimed
  for a schedule of several starts.
* Nothing is claimed about a grammar that is not productive: the hypothesis is used.

## Tags

skeleton, census, shape, rigid component, exponential growth, graft, doubling, occupancy,
distinct count, discovery exponent, logarithmic discovery
-/

@[expose] public section
section NonRigidGrowth

open scoped BigOperators ENNReal

open Filter ExpGrowth

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace CensusShape

open Condensation DerivationSizeCount DerivationDoubling DerivationCount

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Grafting is injective -/

/-- **Grafting is injective** in the derivation grafted. Here the production references the rule of
that derivation. -/
theorem graft_injective {T S : V} (p : G.Production T) (hS : G.mult T p S ≠ 0)
    (fill : ∀ U : V, G.Derivation U) :
    Function.Injective (fun w : G.Derivation S => graft p w fill) := by
  intro w w' hww
  simp only [graft] at hww
  have hch := Skeleton.node_children_inj p hww
  have h2 := congrFun (congrFun hch S) (⟨0, Nat.pos_of_ne_zero hS⟩ : Fin (G.mult T p S))
  simpa using h2

omit [DecidableEq V] in
/-- **Lifting along a reference path.** Every derivation of the reached rule is carried injectively
to a derivation of the reaching rule, no smaller and larger by at most a pad fixed by the path. Here
every rule has a complete derivation. -/
theorem exists_inj_lift (habs : G.Absorbing) {A B : V}
    (h : Relation.ReflTransGen (Refs G) A B) :
    ∃ (M : ℕ) (f : G.Derivation B → G.Derivation A), Function.Injective f ∧
      (∀ w, nodeCount w ≤ nodeCount (f w)) ∧ ∀ w, nodeCount (f w) ≤ nodeCount w + M := by
  classical
  induction h with
  | refl => exact ⟨0, id, Function.injective_id, fun w => le_rfl, fun w => by simp⟩
  | @tail U₁ U₂ _ hstep ih =>
      obtain ⟨M, f, hfinj, hfge, hfle⟩ := ih
      obtain ⟨p, hp⟩ := hstep
      set fill : ∀ U : V, G.Derivation U := fun U => (habs U).some with hfill
      refine ⟨M + (1 + ∑ c : Σ U : V, Fin (G.mult U₁ p U), nodeCount (fill c.1)),
        fun w => f (graft p w fill), hfinj.comp (graft_injective p hp fill),
        fun w => ?_, fun w => ?_⟩
      · exact le_trans (le_of_lt (nodeCount_lt_nodeCount_graft p hp w fill))
          (hfge (graft p w fill))
      · dsimp only
        have h₁ := hfle (graft p w fill)
        have h₂ := nodeCount_graft_le p hp w fill
        omega

/-! ### The two doubling pairs -/

omit [DecidableEq V] in
/-- **A doubling pair from a spare reference.** A production that returns to its own rule along a
reference path, and carries a reference, other than the returning one, to a rule with two
derivations, gives two ways round the component. Here every rule has a complete derivation. -/
theorem nonempty_doubling_of_ref (habs : G.Absorbing) {T S U : V} (p : G.Production T)
    (hS : G.mult T p S ≠ 0) (hlift : Relation.ReflTransGen (Refs G) S T)
    (i : Fin (G.mult T p U)) (href : ¬ (U = S ∧ i.val = 0))
    {x y : G.Derivation U} (hxy : x ≠ y) :
    Nonempty (Doubling G T) := by
  classical
  obtain ⟨M, f, hfinj, hfge, hfle⟩ := exists_inj_lift habs hlift
  set fill : ∀ W : V, G.Derivation W := fun W => (habs W).some with hfill
  set g : Bool → ∀ W : V, G.Derivation W :=
    fun b => Function.update fill U (bif b then x else y) with hg
  refine ⟨{
    toFun := fun b w => graft p (f w) (g b)
    pad := M + (1 + ∑ c : Σ W : V, Fin (G.mult T p W), nodeCount (g false c.1))
      + (1 + ∑ c : Σ W : V, Fin (G.mult T p W), nodeCount (g true c.1))
    injective := fun b => (graft_injective p hS (g b)).comp hfinj
    ne := ?_
    lt_nodeCount := ?_
    nodeCount_le := ?_ }⟩
  · intro w w' heq
    simp only [graft] at heq
    have hch := Skeleton.node_children_inj p heq
    have h2 := congrFun (congrFun hch U) i
    rw [dif_neg href, dif_neg href] at h2
    rw [hg] at h2
    simp only [Function.update_self, cond_false, cond_true] at h2
    exact hxy h2.symm
  · intro b w
    exact lt_of_le_of_lt (hfge w) (nodeCount_lt_nodeCount_graft p hS (f w) (g b))
  · intro b w
    have h₁ := nodeCount_graft_le p hS (f w) (g b)
    have h₂ := hfle w
    cases b
    · omega
    · omega

omit [DecidableEq V] in
/-- **A doubling pair from two staying productions.** Two different productions of a rule, each
returning to the rule along a reference path, give two ways round the component. Here every rule has
a complete derivation. -/
theorem nonempty_doubling_of_ne_production (habs : G.Absorbing) {T Sp Sq : V} {p q : G.Production T}
    (hpq : p ≠ q) (hp : G.mult T p Sp ≠ 0) (hq : G.mult T q Sq ≠ 0)
    (hlp : Relation.ReflTransGen (Refs G) Sp T) (hlq : Relation.ReflTransGen (Refs G) Sq T) :
    Nonempty (Doubling G T) := by
  classical
  obtain ⟨Mp, fp, hfpinj, hfpge, hfple⟩ := exists_inj_lift habs hlp
  obtain ⟨Mq, fq, hfqinj, hfqge, hfqle⟩ := exists_inj_lift habs hlq
  set fill : ∀ W : V, G.Derivation W := fun W => (habs W).some with hfill
  refine ⟨{
    toFun := fun b => match b with
      | false => fun w => graft p (fp w) fill
      | true => fun w => graft q (fq w) fill
    pad := (Mp + (1 + ∑ c : Σ W : V, Fin (G.mult T p W), nodeCount (fill c.1)))
      + (Mq + (1 + ∑ c : Σ W : V, Fin (G.mult T q W), nodeCount (fill c.1)))
    injective := ?_
    ne := ?_
    lt_nodeCount := ?_
    nodeCount_le := ?_ }⟩
  · intro b
    cases b
    · exact (graft_injective p hp fill).comp hfpinj
    · exact (graft_injective q hq fill).comp hfqinj
  · intro w w' heq
    simp only [graft] at heq
    injection heq with _ h1 _
    exact hpq h1
  · intro b w
    cases b
    · exact lt_of_le_of_lt (hfpge w) (nodeCount_lt_nodeCount_graft p hp (fp w) fill)
    · exact lt_of_le_of_lt (hfqge w) (nodeCount_lt_nodeCount_graft q hq (fq w) fill)
  · intro b w
    cases b
    · dsimp only
      have h₁ := nodeCount_graft_le p hp (fp w) fill
      have h₂ := hfple w
      omega
    · dsimp only
      have h₁ := nodeCount_graft_le q hq (fq w) fill
      have h₂ := hfqle w
      omega

/-! ### Reading the failures of rigidity -/

/-- **Every failure of rigidity produces a doubling pair at a rule of the component.** Here `G` is
productive and `C` is a cyclic component. -/
theorem exists_doubling_of_not_isRigid (hprod : G.Productive) {C : Finset V}
    (hC : C ∈ cycComponents G) (hnr : ¬ IsRigid G C) :
    ∃ T ∈ C, Nonempty (Doubling G T) := by
  classical
  have habs : G.Absorbing := G.absorbing_iff_productive.mpr hprod
  have hsplit : (¬ ∀ R ∈ C, IsLinearComponent G R) ∨ (¬ ∀ R ∈ C, ∃! p : G.Production R, IsStay G R
      p) ∨
      ¬ (∀ R ∈ C, ∀ p : G.Production R, IsStay G R p → ∀ S ∉ C, G.mult R p S ≠ 0 →
        Nonempty (Unique (G.Derivation S))) := by
    by_contra hcon
    push Not at hcon
    exact hnr ⟨hC, hcon.1, hcon.2.1, hcon.2.2⟩
  rcases hsplit with h | h | h
  · -- a production of the component keeps two reference occurrences inside it
    push Not at h
    obtain ⟨R, hRC, hnlin⟩ := h
    have hCeq : component G R = C := component_eq_of_mem_cycComponents hC hRC
    have hnac : ¬ IsAcyclicComponent G R := not_isAcyclicComponent_of_mem_cycComponents hC hRC
    have h2 : ¬ ∀ S ∈ component G R, ∀ p : G.Production S, stayMult G S p ≤ 1 := fun hh => hnlin
        ⟨hnac,
        hh⟩
    push Not at h2
    obtain ⟨S, hSmem, p, hp2⟩ := h2
    have hSC : S ∈ C := hCeq ▸ hSmem
    have hcompS : component G S = component G R := component_eq_of_mem G hSmem
    have hstay : 2 ≤ ∑ U ∈ component G S, G.mult S p U := by
      have hsm : stayMult G S p = ∑ U ∈ component G S, G.mult S p U := rfl
      omega
    have hreachself : ∀ U ∈ component G S, ReachByStep G U U := by
      intro U hU
      refine reach_self_of_not_isAcyclicComponent G ?_
      exact not_isAcyclicComponent_of_mem_cycComponents hC (hCeq ▸ (hcompS ▸ hU))
    by_cases hbig : ∃ U ∈ component G S, 2 ≤ G.mult S p U
    · obtain ⟨U, hUmem, hU2⟩ := hbig
      obtain ⟨x, y, hxy⟩ := exists_ne_derivation habs (hreachself U hUmem)
      exact ⟨S, hSC, nonempty_doubling_of_ref habs p (by omega)
        (reflTransGen_of_mem_component hUmem) (⟨1, by omega⟩ : Fin (G.mult S p U)) (by simp) hxy⟩
    · push Not at hbig
      have hle : ∑ U ∈ (component G S).filter (fun U => G.mult S p U ≠ 0), G.mult S p U
          ≤ ((component G S).filter (fun U => G.mult S p U ≠ 0)).card := by
        refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) (by simp)
        intro U hU
        have := hbig U (Finset.mem_filter.mp hU).1
        omega
      have hsum : ∑ U ∈ (component G S).filter (fun U => G.mult S p U ≠ 0), G.mult S p U
          = ∑ U ∈ component G S, G.mult S p U := Finset.sum_filter_ne_zero _
      have hcard : 1 < ((component G S).filter (fun U => G.mult S p U ≠ 0)).card := by omega
      obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := Finset.one_lt_card.mp hcard
      obtain ⟨hU₁mem, hU₁ne⟩ := Finset.mem_filter.mp hU₁
      obtain ⟨hU₂mem, hU₂ne⟩ := Finset.mem_filter.mp hU₂
      obtain ⟨x, y, hxy⟩ := exists_ne_derivation habs (hreachself U₂ hU₂mem)
      exact ⟨S, hSC, nonempty_doubling_of_ref habs p hU₁ne
        (reflTransGen_of_mem_component hU₁mem) (⟨0, Nat.pos_of_ne_zero hU₂ne⟩ : Fin (G.mult S p U₂))
        (by simp [Ne.symm hne]) hxy⟩
  · -- a rule of the component carries two staying productions
    push Not at h
    obtain ⟨R, hRC, hnu⟩ := h
    have hnac : ¬ IsAcyclicComponent G R := not_isAcyclicComponent_of_mem_cycComponents hC hRC
    have hcrit : IsOnCycle G R := by
      by_contra hc
      exact hnac ((isAcyclicComponent_iff_not_isOnCycle G R).mpr hc)
    obtain ⟨p, hp⟩ := hcrit
    have h2 : ∃ q : G.Production R, IsStay G R q ∧ q ≠ p := by
      by_contra hc
      push Not at hc
      exact hnu ⟨p, hp, fun y hy => hc y hy⟩
    obtain ⟨q, hq, hqp⟩ := h2
    obtain ⟨Sp, hSpmem, hSpne⟩ := hp
    obtain ⟨Sq, hSqmem, hSqne⟩ := hq
    exact ⟨R, hRC, nonempty_doubling_of_ne_production habs hqp hSqne hSpne
      (reflTransGen_of_mem_component hSqmem) (reflTransGen_of_mem_component hSpmem)⟩
  · -- a stay references a rule outside the component with two derivations
    push Not at h
    obtain ⟨R, hRC, p, hp, S, hSC, hmult, hnu⟩ := h
    have hCeq : component G R = C := component_eq_of_mem_cycComponents hC hRC
    have hne : ∃ x y : G.Derivation S, x ≠ y := by
      obtain ⟨w₀⟩ := habs S
      by_contra hc
      push Not at hc
      exact hnu.false ⟨⟨w₀⟩, fun a => hc a w₀⟩
    obtain ⟨x, y, hxy⟩ := hne
    obtain ⟨Sp, hSpmem, hSpne⟩ := hp
    have hSne : S ≠ Sp := by
      rintro rfl
      exact hSC (hCeq ▸ hSpmem)
    exact ⟨R, hRC, nonempty_doubling_of_ref habs p hSpne (reflTransGen_of_mem_component hSpmem)
      (⟨0, Nat.pos_of_ne_zero hmult⟩ : Fin (G.mult R p S)) (by simp [hSne]) hxy⟩

/-- **A reachable cyclic component that is not rigid makes the census of the start grow
exponentially.** Here `G` is productive. -/
theorem zero_lt_expGrowthSup_of_not_isRigid (hprod : G.Productive) {s : V} {C : Finset V}
    (hC : C ∈ cycComponents G) (hreach : ∃ R ∈ C, R ∈ downClosure G s) (hnr : ¬ IsRigid G C) :
    0 < expGrowthSup (fun n => (exactCount G s n : ℝ≥0∞)) := by
  classical
  have habs : G.Absorbing := G.absorbing_iff_productive.mpr hprod
  obtain ⟨T, hTC, hD⟩ := exists_doubling_of_not_isRigid hprod hC hnr
  obtain ⟨D⟩ := hD
  obtain ⟨R₀, hR₀C, hR₀s⟩ := hreach
  have h1 : Relation.ReflTransGen (Refs G) s R₀ := by
    rcases (mem_downClosure G s R₀).mp hR₀s with rfl | hr
    · exact Relation.ReflTransGen.refl
    · exact hr.to_reflTransGen
  have h2 : Relation.ReflTransGen (Refs G) R₀ T := by
    refine reflTransGen_of_mem_comp' ?_
    rw [component_eq_of_mem_cycComponents hC hR₀C]
    exact hTC
  obtain ⟨M, f, hfinj, hfge, hfle⟩ := exists_inj_lift habs (h1.trans h2)
  obtain ⟨τ₀⟩ := habs T
  exact zero_lt_expGrowthSup_exactCount D τ₀ f hfinj hfge hfle

/-- **A reachable cyclic component that is not rigid makes the census growth positive.** Here `G` is
productive. -/
theorem zero_lt_censusGrowth_of_not_isRigid (hprod : G.Productive) (Q : G.ProdFun) {s : V}
    {C : Finset V} (hC : C ∈ cycComponents G) (hreach : ∃ R ∈ C, R ∈ downClosure G s)
    (hnr : ¬ IsRigid G C) : 0 < G.censusGrowth Q s := by
  rw [G.censusGrowth_eq Q s, G.pressure_eq Q s 0]
  have hfun : (fun n => G.strataSum Q s n 0) = fun n => ((exactCount G s n : ℕ) : ℝ≥0∞) := by
    funext n
    rw [← G.census_eq Q s n, census_eq_exactCount]
  rw [hfun]
  exact zero_lt_expGrowthSup_of_not_isRigid hprod hC hreach hnr

end CensusShape

open MeasureTheory Topology PricedGrammars.Condensation
    in
open scoped NNReal in
/-- **Many derivations of one size, at a logarithmic size.** On a productive grammar with a
cyclic component reachable from `s` that is not rigid, there are `a ≥ 0` and `b` such that for
every `X ≥ 1` some size `n ≤ a ln X + b` carries at least `X` derivations from `s`. (A doubling
pair of the component makes `2^k` derivations of sizes in a window of width linear in `k`.) -/
theorem Skeleton.exists_exactCount_ge_of_not_isRigid {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G)
    (hreach : ∃ R ∈ C, R ∈ PricedGrammars.Condensation.downClosure G s)
    (hnr : ¬PricedGrammars.Condensation.IsRigid G C) : ∃ a b, (0 : ℝ) ≤ a ∧ ∀ (X : ℝ), (1 :
    ℝ) ≤ X → ∃ n, X ≤ (↑(PricedGrammars.DerivationSizeCount.exactCount G s n) : ℝ) ∧ (↑n :
    ℝ) ≤ a * Real.log X + b := by
  classical
  have habs : G.Absorbing := G.absorbing_iff_productive.mpr hG
  obtain ⟨T, hTC, hD⟩ := CensusShape.exists_doubling_of_not_isRigid hG hC hnr
  obtain ⟨D⟩ := hD
  obtain ⟨R₀, hR₀C, hR₀s⟩ := hreach
  have h1 : Relation.ReflTransGen (Refs G) s R₀ := by
    rcases (mem_downClosure G s R₀).mp hR₀s with rfl | hr
    · exact Relation.ReflTransGen.refl
    · exact hr.to_reflTransGen
  have h2 : Relation.ReflTransGen (Refs G) R₀ T := by
    refine CensusShape.reflTransGen_of_mem_comp' ?_
    rw [CensusShape.component_eq_of_mem_cycComponents hC hR₀C]
    exact hTC
  obtain ⟨M, f, hfinj, hfge, hfle⟩ := CensusShape.exists_inj_lift habs (h1.trans h2)
  obtain ⟨τ₀⟩ := habs T
  have htow := DerivationDoubling.two_pow_le_sum_exactCount_lift D τ₀ f hfinj hfge hfle
  set n0 := DerivationLaw.nodeCount τ₀ + M with hn0
  set p := D.pad with hp
  set Cc : ℕ := n0 + 2 * p + 1 with hCc
  have hCc1 : (1 : ℝ) ≤ Cc := by exact_mod_cast (by omega : 1 ≤ Cc)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * p / Real.log 2, n0 + 2 * p * (Real.log Cc / Real.log 2 + 1), by positivity,
    fun X hX => ?_⟩
  set j : ℕ := ⌈Real.logb 2 (X * Cc)⌉₊ with hj
  have hXC : 0 < X * Cc := by positivity
  have h2j : X * Cc ≤ (2 : ℝ) ^ j := by
    calc X * Cc = (2 : ℝ) ^ Real.logb 2 (X * Cc) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hXC).symm
      _ ≤ (2 : ℝ) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ j := Real.rpow_natCast 2 j
  set S := Finset.Icc (2 * j) (n0 + 2 * j * p) with hS
  have hsum := htow (2 * j)
  rw [← hS] at hsum
  obtain ⟨m, hmS, hm⟩ : ∃ m ∈ S, 2 ^ (2 * j) ≤ S.card * DerivationSizeCount.exactCount G s m := by
    by_contra hcon
    push Not at hcon
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum
      exact absurd hsum (not_le.2 (by positivity))
    have hlt := Finset.sum_lt_sum_of_nonempty hne hcon
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
    exact absurd hsum (not_le.2 (Nat.lt_of_mul_lt_mul_left hlt))
  have hcard : S.card ≤ Cc * 2 ^ j := by
    have hj1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h1 : S.card ≤ n0 + 2 * j * p + 1 := by rw [hS, Nat.card_Icc]; omega
    have h2 : n0 + 2 * j * p + 1 ≤ Cc * (j + 1) := by rw [hCc]; nlinarith
    exact h1.trans (h2.trans (Nat.mul_le_mul_left _ hj1))
  have hge : 2 ^ j ≤ Cc * DerivationSizeCount.exactCount G s m := by
    have : 2 ^ j * 2 ^ j ≤ 2 ^ j * (Cc * DerivationSizeCount.exactCount G s m) := by
      calc 2 ^ j * 2 ^ j = 2 ^ (2 * j) := by rw [← pow_add]; ring_nf
        _ ≤ S.card * DerivationSizeCount.exactCount G s m := hm
        _ ≤ Cc * 2 ^ j * DerivationSizeCount.exactCount G s m := Nat.mul_le_mul_right _ hcard
        _ = 2 ^ j * (Cc * DerivationSizeCount.exactCount G s m) := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have hmle : m ≤ n0 + 2 * j * p := (Finset.mem_Icc.1 hmS).2
  refine ⟨m, ?_, ?_⟩
  · have hger : (2 : ℝ) ^ j ≤ Cc * DerivationSizeCount.exactCount G s m := by exact_mod_cast hge
    have : X * Cc ≤ Cc * DerivationSizeCount.exactCount G s m := h2j.trans hger
    nlinarith
  · have hjle : (j : ℝ) ≤ Real.logb 2 (X * Cc) + 1 := by
      have h1XC : (1 : ℝ) ≤ X * Cc := by nlinarith
      have := Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) one_lt_two h1XC)
      linarith
    have hlogb : Real.logb 2 (X * Cc) = (Real.log X + Real.log Cc) / Real.log 2 := by
      rw [Real.logb, Real.log_mul (by positivity) (by positivity)]
    have hmr : (m : ℝ) ≤ n0 + 2 * j * p := by exact_mod_cast hmle
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hjle (by positivity : (0 : ℝ) ≤ 2 * p)
    rw [hlogb] at this
    have e : 2 * (p : ℝ) * ((Real.log X + Real.log Cc) / Real.log 2 + 1) =
        2 * p / Real.log 2 * Real.log X + 2 * p * (Real.log Cc / Real.log 2 + 1) := by
      field_simp
      ring
    nlinarith

end PricedGrammars

end NonRigidGrowth

section RigidDiscovery

open scoped BigOperators ENNReal

open Filter ExpGrowth MeasureTheory

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace CensusShape

open Condensation DerivationSizeCount RigidCensusPolynomial RigidDiscoveryExponent

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected distinct count of `N` draws, cut at a size budget `T`**: it is at most the number
of derivations of size at most `T`, plus `N·e^(−tT)` times the exponential moment
of the size at `t`. Here `Q` is proper and subcritical, and `t` is positive. -/
theorem lintegral_distinctCount_le {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) {t : ℝ} (ht : 0 < t) (N T : ℕ) :
    ∫⁻ ω : Fin N → G.Derivation s, (ProbabilityTheory.Occupancy.distinctCount ω : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin N => G.derivationMeasure Q hQp s)
      ≤ (sizeCount G s T : ℝ≥0∞)
        + (N : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(t * T)))
          * ∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
              ∂G.derivationMeasure Q hQp s) := by
  classical
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    G.isProbabilityMeasure_derivationMeasure hQp hsub s
  set μ := G.derivationMeasure Q hQp s with hμ
  have hatom : ∀ τ : G.Derivation s,
      μ {τ} = ENNReal.ofReal (Skeleton.Derivation.prob Q τ) := fun τ =>
    RootConditioning.derivationMeasure_singleton G hQp hsub τ
  have hnn : ∀ τ : G.Derivation s, 0 ≤ Skeleton.Derivation.prob Q τ := fun τ =>
    Skeleton.Derivation.prob_nonneg (fun U q => hQp.1 U q) τ
  have hle1 : ∀ τ : G.Derivation s, Skeleton.Derivation.prob Q τ ≤ 1 := by
    intro τ
    have : μ {τ} ≤ 1 := prob_le_one
    rw [hatom τ] at this
    exact (ENNReal.ofReal_le_one).mp this
  have hA : ∑' τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ))) * μ {τ}
      = ∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ))) ∂μ := by
    rw [hμ, lintegral_exp_eq_tsum hQp hsub s t]
    exact tsum_congr fun τ => by rw [RootConditioning.derivationMeasure_singleton G hQp hsub τ]
  rw [ProbabilityTheory.Occupancy.lintegral_distinctCount]
  have hprodN : ∀ τ : G.Derivation s, ∏ _i : Fin N, (1 - μ {τ}) = (1 - μ {τ}) ^ N := by
    intro τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ τ : G.Derivation s, 1 - ∏ _i : Fin N, (1 - μ {τ})
      ≤ (if nodeCount τ ≤ T then (1 : ℝ≥0∞) else 0)
        + (N : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(t * T)))
          * (ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ))) * μ {τ})) := by
    intro τ
    rw [hprodN τ]
    by_cases hT : nodeCount τ ≤ T
    · simp only [if_pos hT]
      exact le_trans tsub_le_self le_self_add
    · simp only [if_neg hT, zero_add]
      have hbern : 1 - (1 - μ {τ}) ^ N ≤ (N : ℝ≥0∞) * μ {τ} := by
        rw [hatom τ]
        exact Occupancy.DrawFamily.one_sub_one_sub_pow_le _ N
      refine le_trans hbern ?_
      have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(t * T)))
          * ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_zero]
        refine Real.exp_le_exp.mpr ?_
        have hTle : (T : ℝ) ≤ (nodeCount τ : ℝ) := by
          have : T ≤ nodeCount τ := by omega
          exact_mod_cast this
        nlinarith [ht.le]
      have hstep : μ {τ} ≤ ENNReal.ofReal (Real.exp (-(t * T)))
          * (ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ))) * μ {τ}) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (zero_le) hexp
      gcongr
  refine le_trans (ENNReal.tsum_le_tsum hpt) ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine add_le_add ?_ ?_
  · -- the small derivations
    have : Finite {τ : G.Derivation s // nodeCount τ ≤ T} :=
      Finite.of_injective (β := {τ : G.Derivation s // nodeCount τ ∈ Finset.range (T + 1)})
        (fun τ => ⟨τ.1, Finset.mem_range.mpr (Nat.lt_succ_of_le τ.2)⟩)
        fun a b hab => Subtype.ext (by simpa using hab)
    refine le_of_eq ?_
    calc ∑' τ : G.Derivation s, (if nodeCount τ ≤ T then (1 : ℝ≥0∞) else 0)
        = ∑' _ : {τ : G.Derivation s | nodeCount τ ≤ T}, (1 : ℝ≥0∞) := by
          rw [tsum_subtype {τ : G.Derivation s | nodeCount τ ≤ T} fun _ => (1 : ℝ≥0∞)]
          exact tsum_congr fun τ => by simp [Set.indicator_apply]
      _ = (sizeCount G s T : ℝ≥0∞) := by
          have : Finite ↑{τ : G.Derivation s | nodeCount τ ≤ T} := this
          rw [ENNReal.tsum_set_one, sizeCount, Set.encard, ENat.card_eq_coe_natCard]
          rfl
  · rw [hA]

/-- **The expected distinct count of `N` draws, cut at a size budget.** Here `Q` is proper and
subcritical, `t` is positive, the exponential moment of the size at `t` is finite, and the budget
`T` satisfies `N·e^(−tT) ≤ 1`. -/
theorem integral_distinctCountUpto_le {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) {t : ℝ} (ht : 0 < t) (N T : ℕ)
    (hA : ∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
            ∂G.derivationMeasure Q hQp s ≠ ⊤)
    (hNT : (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t * T))) ≤ 1) :
    ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)
      ≤ (sizeCount G s T : ℝ)
        + (∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
            ∂G.derivationMeasure Q hQp s).toReal := by
  classical
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    G.isProbabilityMeasure_derivationMeasure hQp hsub s
  set A := ∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
    ∂G.derivationMeasure Q hQp s with hAdef
  rw [ProbabilityTheory.Occupancy.integral_distinctCountUpto (fun _ : ℕ => G.derivationMeasure Q hQp
      s) N]
  have hnonneg : (0 : ℝ) ≤ ∫ ω : Fin N → G.Derivation s, (ProbabilityTheory.Occupancy.distinctCount
      ω : ℝ)
      ∂(Measure.pi fun _ : Fin N => G.derivationMeasure Q hQp s) :=
    integral_nonneg fun ω => Nat.cast_nonneg _
  have heq : ∫ ω : Fin N → G.Derivation s, (ProbabilityTheory.Occupancy.distinctCount ω : ℝ)
      ∂(Measure.pi fun _ : Fin N => G.derivationMeasure Q hQp s)
      = (∫⁻ ω : Fin N → G.Derivation s, (ProbabilityTheory.Occupancy.distinctCount ω : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin N => G.derivationMeasure Q hQp s)).toReal := by
    rw [ProbabilityTheory.Occupancy.lintegral_distinctCount_eq_ofReal
      (fun _ : Fin N => G.derivationMeasure Q hQp s), ENNReal.toReal_ofReal hnonneg]
  rw [heq]
  have htail : (N : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(t * T))) * A) ≤ A := by
    rw [← mul_assoc]
    calc (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t * T))) * A ≤ 1 * A := by gcongr
      _ = A := one_mul A
  have hfin : (sizeCount G s T : ℝ≥0∞)
      + (N : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(t * T))) * A) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ne_top_of_le_ne_top hA htail⟩
  refine le_trans (ENNReal.toReal_mono hfin (lintegral_distinctCount_le hQp hsub s ht N T)) ?_
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top hA htail)]
  exact add_le_add (le_of_eq (ENNReal.toReal_natCast _)) (ENNReal.toReal_mono hA htail)

/-- **The rate.** On a reach whose cyclic components are all rigid the expected number of distinct
derivations among the first `N` draws is `O((log N)^K)`, with `K = Σ_{j ≤ h} b^j`, `h` the
condensation height and `b` the largest number of references of a production. Here `G` is productive
and `Q` proper and subcritical. -/
theorem isBigO_integral_distinctCountUpto (hprod : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {s : V}
    (hrig : ∀ C ∈ cycComponents G, (∃ T ∈ C, T ∈ downClosure G s) → IsRigid G C) :
    (fun N : ℕ => ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s))
      =O[atTop] (fun N : ℕ => Real.log N ^
        (∑ j ∈ Finset.range (condensationHeight G + 1), G.maxMult ^ j)) := by
  classical
  obtain ⟨t, ht, hmom⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQp hsub
  have hA : (∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
      ∂G.derivationMeasure Q hQp s) ≠ ⊤ := hmom s
  have hD : 1 ≤ G.maxDeg := one_le_maxDeg s
  have hs : s ∈ downClosure G s := (mem_downClosure G s s).mpr (Or.inl rfl)
  set K := ∑ j ∈ Finset.range (condensationHeight G + 1), G.maxMult ^ j with hKdef
  set Areal := (∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
      ∂G.derivationMeasure Q hQp s).toReal with hAreal
  refine Asymptotics.isBigO_iff.mpr ⟨((G.maxDeg : ℝ) * (2 / t + 2)) ^ K + Areal, ?_⟩
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop 1, hev] with N hN hlogN
  have hN0 : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set T := ⌈2 * Real.log N / t⌉₊ with hTdef
  have hTge : 2 * Real.log N / t ≤ (T : ℝ) := Nat.le_ceil _
  have hTlt : (T : ℝ) < 2 * Real.log N / t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  -- the tail is bounded
  have hNT : (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t * T))) ≤ 1 := by
    have hreal : (N : ℝ) * Real.exp (-(t * T)) ≤ 1 := by
      have hlog : Real.log N ≤ t * (T : ℝ) := by
        have := (div_le_iff₀ ht).mp hTge
        linarith
      calc (N : ℝ) * Real.exp (-(t * T)) ≤ (N : ℝ) * Real.exp (-Real.log N) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hN0.le
        _ = 1 := by
            rw [Real.exp_neg, Real.exp_log hN0]
            field_simp
    calc (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t * T)))
        = ENNReal.ofReal ((N : ℝ) * Real.exp (-(t * T))) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          simp
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hreal
      _ = 1 := ENNReal.ofReal_one
  -- the head is polynomial in the budget
  have hhead : (sizeCount G s T : ℝ) ≤ (((G.maxDeg * (T + 1)) ^ K : ℕ) : ℝ) := by
    have hnat : sizeCount G s T ≤ (G.maxDeg * (T + 1)) ^ K := by
      refine le_trans (sizeCount_le_pow hprod hrig T s hs) ?_
      refine Nat.pow_le_pow_right ?_ ?_
      · exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero T))
      · exact offspringExponent_mono _ (componentRank_le_condensationHeight G s)
    exact_mod_cast hnat
  -- the budget is logarithmic
  have hbudget : (((G.maxDeg * (T + 1)) ^ K : ℕ) : ℝ)
      ≤ ((G.maxDeg : ℝ) * (2 / t + 2)) ^ K * Real.log N ^ K := by
    have hbase : ((G.maxDeg * (T + 1) : ℕ) : ℝ) ≤ (G.maxDeg : ℝ) * (2 / t + 2) * Real.log N := by
      have hT1 : ((T : ℝ) + 1) ≤ (2 / t + 2) * Real.log N := by
        have h2 : 2 * Real.log N / t = (2 / t) * Real.log N := by ring
        have h3 : (1 : ℝ) ≤ Real.log N := hlogN
        nlinarith [hTlt, h2, h3]
      have hDpos : (0 : ℝ) ≤ (G.maxDeg : ℝ) := by positivity
      calc ((G.maxDeg * (T + 1) : ℕ) : ℝ) = (G.maxDeg : ℝ) * ((T : ℝ) + 1) := by push_cast; ring
        _ ≤ (G.maxDeg : ℝ) * ((2 / t + 2) * Real.log N) :=
            mul_le_mul_of_nonneg_left hT1 hDpos
        _ = (G.maxDeg : ℝ) * (2 / t + 2) * Real.log N := by ring
    calc (((G.maxDeg * (T + 1)) ^ K : ℕ) : ℝ)
        = (((G.maxDeg * (T + 1) : ℕ) : ℝ)) ^ K := by push_cast; ring
      _ ≤ ((G.maxDeg : ℝ) * (2 / t + 2) * Real.log N) ^ K :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = ((G.maxDeg : ℝ) * (2 / t + 2)) ^ K * Real.log N ^ K := by
          rw [mul_pow]
  -- assemble
  have hint := integral_distinctCountUpto_le hQp hsub s ht N T hA hNT
  have hlogpow : (1 : ℝ) ≤ Real.log N ^ K := one_le_pow₀ hlogN
  have hArealnn : (0 : ℝ) ≤ Areal := ENNReal.toReal_nonneg
  have hintnn : (0 : ℝ) ≤ ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω
      ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) :=
    integral_nonneg fun ω => ProbabilityTheory.Occupancy.distinctCountUpto_nonneg N ω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hintnn,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log N ^ K)]
  calc ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)
      ≤ (sizeCount G s T : ℝ) + Areal := hint
    _ ≤ ((G.maxDeg : ℝ) * (2 / t + 2)) ^ K * Real.log N ^ K + Areal :=
        add_le_add (le_trans hhead hbudget) le_rfl
    _ ≤ ((G.maxDeg : ℝ) * (2 / t + 2)) ^ K * Real.log N ^ K
          + Areal * Real.log N ^ K :=
        add_le_add le_rfl (le_mul_of_one_le_right hArealnn hlogpow)
    _ = (((G.maxDeg : ℝ) * (2 / t + 2)) ^ K + Areal) * Real.log N ^ K := by ring

end CensusShape

end PricedGrammars

end RigidDiscovery

section ModalityDichotomy

open scoped BigOperators ENNReal

open Filter ExpGrowth MeasureTheory

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace CensusShapeTheory

open Condensation DerivationSizeCount RigidCensusPolynomial CensusShape
open RigidDiscoveryExponent CensusShape ProbabilityTheory.Occupancy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The dichotomy.** Here `G` is productive. -/
theorem zero_lt_censusGrowth_iff (hprod : G.Productive) (Q : G.ProdFun)
    (s : V) :
    0 < G.censusGrowth Q s ↔ ∃ C ∈ cycComponents G,
      (∃ R ∈ C, R ∈ downClosure G s) ∧ ¬ IsRigid G C := by
  constructor
  · intro hpos
    by_contra hcon
    push Not at hcon
    exact absurd (censusGrowth_le_zero hprod Q (fun C hC hreach => hcon C hC hreach))
      (not_le.mpr hpos)
  · rintro ⟨C, hC, hreach, hnr⟩
    exact zero_lt_censusGrowth_of_not_isRigid hprod Q hC hreach hnr

/-- **A reachable branching component grows the census exponentially.** Here `G` is productive. -/
theorem zero_lt_censusGrowth_of_isBranchingComponent (hprod : G.Productive) (Q : G.ProdFun) {s R :
    V}
    (hR : R ∈ downClosure G s) (hbr : IsBranchingComponent G R) : 0 < G.censusGrowth Q s := by
  classical
  obtain ⟨S, hSmem, p, hp2⟩ := hbr
  have hnac : ¬ IsAcyclicComponent G R := by
    intro hac
    rw [hac.1, Finset.mem_singleton] at hSmem
    subst hSmem
    have hsm : stayMult G S p = ∑ U ∈ component G S, G.mult S p U := rfl
    rw [hac.1, Finset.sum_singleton] at hsm
    exact hac.2 ⟨p, by omega⟩
  refine zero_lt_censusGrowth_of_not_isRigid hprod Q ((mem_cycComponents G _).mpr ⟨R, hnac, rfl⟩)
    ⟨R, mem_component_self G R, hR⟩ ?_
  intro hrig
  have hlin := hrig.2.1 R (mem_component_self G R)
  have := hlin.2 S hSmem p
  omega

/-- **A reachable linear component with two stays at one rule grows the census exponentially.** Here
`G` is productive. -/
theorem zero_lt_censusGrowth_of_two_stays (hprod : G.Productive) (Q : G.ProdFun) {s R : V}
    (hR : R ∈ downClosure G s) (hlin : IsLinearComponent G R) {p q : G.Production R} (hpq : p ≠ q)
    (hp : IsStay G R p) (hq : IsStay G R q) : 0 < G.censusGrowth Q s := by
  refine zero_lt_censusGrowth_of_not_isRigid hprod Q ((mem_cycComponents G _).mpr ⟨R, hlin.1, rfl⟩)
    ⟨R, mem_component_self G R, hR⟩ ?_
  intro hrig
  obtain ⟨p₀, -, huniq⟩ := hrig.2.2.1 R (mem_component_self G R)
  exact hpq ((huniq p hp).trans (huniq q hq).symm)

/-- **A stay of a reachable cyclic component referencing a rule with two derivations grows the
census exponentially.** Here `G` is productive and the referenced rule lies outside the component.
-/
theorem zero_lt_censusGrowth_of_exit_two_derivations (hprod : G.Productive) (Q : G.ProdFun) {s R :
    V}
    (hR : R ∈ downClosure G s) (hnac : ¬ IsAcyclicComponent G R) {p : G.Production R} (hp : IsStay G
        R p)
    {S : V} (hS : S ∉ component G R) (hmult : G.mult R p S ≠ 0) {τ τ' : G.Derivation S}
    (hττ : τ ≠ τ') : 0 < G.censusGrowth Q s := by
  refine zero_lt_censusGrowth_of_not_isRigid hprod Q ((mem_cycComponents G _).mpr ⟨R, hnac, rfl⟩)
    ⟨R, mem_component_self G R, hR⟩ ?_
  intro hrig
  obtain ⟨hu⟩ := hrig.2.2.2 R (mem_component_self G R) p hp S hS hmult
  exact hττ ((hu.uniq τ).trans (hu.uniq τ').symm)

/-- **On a rigid reach the discovery exponent is zero.** At every skeleton, productive,
and at every priced law: when every cyclic component the start reaches is rigid, the
discovery exponent is zero. -/
theorem discoveryExponent_eq_zero_of_forall_isRigid (G : Skeleton V)
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hrig : ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      Condensation.IsRigid G C) :
    G.discoveryExponent Q s = 0 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  refine discoveryExponent_eq_zero hQp hsub ?_
  rw [← censusGrowth_eq_expGrowthSup]
  exact censusGrowth_le_zero hprod Q hrig

open Topology in
/-- A branching component below the start makes the growth rate of the census positive. Here `G` is
productive. -/
theorem zero_lt_censusGrowth_of_exists_isBranchingComponent {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive) (Q : G.ProdFun) {s : V}
    (h : ∃ R ∈ PricedGrammars.Condensation.downClosure G s,
        PricedGrammars.Condensation.IsBranchingComponent G R) :
    (0 : EReal) < G.censusGrowth Q s := by
  obtain ⟨R, hR, hbr⟩ := h
  exact zero_lt_censusGrowth_of_isBranchingComponent hprod Q hR hbr

open Topology in
/-- A linear component below the start with two distinct stays makes the growth rate of the census
positive. Here `G` is productive. -/
theorem zero_lt_censusGrowth_of_exists_two_stays {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive) (Q : G.ProdFun) {s : V}
    (h : ∃ R ∈ PricedGrammars.Condensation.downClosure G s,
        PricedGrammars.Condensation.IsLinearComponent G R ∧ ∃ p q, p ≠ q
        ∧ PricedGrammars.Condensation.IsStay G R p
        ∧ PricedGrammars.Condensation.IsStay G R q) :
    (0 : EReal) < G.censusGrowth Q s := by
  obtain ⟨R, hR, hlin, p, q, hpq, hp, hq⟩ := h
  exact zero_lt_censusGrowth_of_two_stays hprod Q hR hlin hpq hp hq

section

open Topology

/-- A cyclic component below the start with a stay that also exits to a rule with two distinct
derivations makes the growth rate of the census positive. Here `G` is productive. -/
theorem zero_lt_censusGrowth_of_exists_exit_two_derivations (hprod : G.Productive)
    (Q : G.ProdFun) {s : V}
    (h : ∃ R ∈ Condensation.downClosure G s, ¬ Condensation.IsAcyclicComponent G R ∧
      ∃ p : G.Production R, Condensation.IsStay G R p ∧ ∃ S ∉ Condensation.component G R,
        G.mult R p S ≠ 0 ∧ ∃ τ τ' : G.Derivation S, τ ≠ τ') :
    0 < G.censusGrowth Q s := by
  obtain ⟨R, hR, hnac, p, hp, S, hS, hmult, τ, τ', hττ⟩ := h
  exact zero_lt_censusGrowth_of_exit_two_derivations hprod Q hR hnac hp hS hmult hττ

end

end CensusShapeTheory

open Topology in
/-- At drawn rows, on a reach whose cyclic components are all rigid, the expected number of distinct
derivations among the first `N` draws is `O((log N)^K)`, with `K = Σ_{j ≤ h} b^j`, `h` the
condensation height and `b` the largest number of references of a production. Here `G` is productive
and the drawn rows `Q` are proper. -/
theorem CensusShape.isBigO_integral_distinctCountUpto_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) {s : V}
    (hrig : ∀ C ∈ PricedGrammars.Condensation.cycComponents G, (∃ R ∈ C, R ∈
        PricedGrammars.Condensation.downClosure G s)
        → PricedGrammars.Condensation.IsRigid G C) :
    (fun N ↦ ∫ (ω : ℕ → G.Derivation s), ProbabilityTheory.Occupancy.distinctCountUpto N ω
    ∂MeasureTheory.Measure.infinitePi fun _ ↦ G.derivationMeasure Q hQp s) =O[Filter.atTop] fun N
        ↦ Real.log
    (↑N : ℝ) ^ (∑ j ∈ Finset.range (PricedGrammars.Condensation.condensationHeight G + (1 :
    ℕ)), G.maxMult ^ j) :=
  isBigO_integral_distinctCountUpto hprod hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hrig

end PricedGrammars

end ModalityDichotomy
