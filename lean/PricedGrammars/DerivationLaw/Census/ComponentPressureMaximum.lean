/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
import PricedGrammars.Classical.Calculus.ExpGrowth
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.DerivationLaw.Census.ComponentPressureRuleFree
import PricedGrammars.DerivationLaw.Census.GradedMass
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.DerivationLaw.Enumeration.OffspringProfile
import PricedGrammars.Skeleton.NodeCountFiberFinite

/-!
# The growth rate of the derivation strata from a start is the largest component rate it reaches

The derivations from a rule, counted by size and weighted by a power of their likelihood, have an
exponential growth rate in the size. Read from a start, that rate is decided component by component:
it is the largest, over the cyclic components of the dependency graph the start reaches, of the
rate of the component. One direction is the transport along a reference path: a component the start
reaches sits under the start. This file proves the other direction, and reads off the two
consequences — a dominant component exists at every order once a cyclic component is reachable, and
the rate is the bottom value when none is.

The other direction goes up the condensation. At a rule whose component is cyclic there is nothing
to do: the component of the rule is one of the components the rule reaches, and it already dominates
the rule. At a rule whose component is acyclic, every rule it references lies strictly below it in
the condensation, and a derivation from the rule is one production applied to an offspring tuple of
derivations of the referenced rules whose sizes add up to one less. So a stratum sum of the rule is
a sum, over the size profiles of an offspring tuple, of products of strata of the referenced rules.
Bounding every factor by one constant times the exponential of a rate above every referenced rule's
own rate turns each product into the same constant power times the exponential of the rate at the
total size, and the profiles totalling a given size are polynomially many: a polynomial factor is
invisible to an exponential rate, so nothing above the referenced rules' rates survives.

## Main results

Where rows appear they are strictly positive, save in the last bullet; the
equality with the supremum,
the acyclic case and the two existence statements ask besides that every rule have a complete
derivation.

* `Skeleton.strataSum_ne_top_of_isPositiveLaw` — a stratum sum is finite.
* `Skeleton.exists_const_strataSum_le` — above the growth rate of every rule of a finite set
  of rules, one finite constant bounds every stratum of every rule of the set against the
  exponential of the rate.
* `OffspringProfile.tsum_profile_le` — an offspring tuple bounded factor by factor is bounded by a
  polynomial in the size times the exponential of the rate (the embedding of the size profiles of an
  offspring tuple into the maps into the sizes they may take is
  `PricedGrammars.DerivationLaw.Enumeration.OffspringProfile`).
* `Skeleton.pressure_le_iSup_refs` — the growth rate at a rule is at most the largest growth
  rate over the rules it references.
* `Skeleton.downClosure_subset_of_reach` — what a reached rule reaches, the reaching rule
  reaches.
* `Skeleton.pressure_le_iSup_componentPressure`,
  `Skeleton.pressure_eq_iSup_componentPressure` — **the growth rate from a start is the
  supremum of the component growth rates over the cyclic components it reaches.**
* `Skeleton.pressure_eq_bot_of_isAcyclicBelow` — with no cyclic component reachable the growth
  rate is the bottom value.
* `Skeleton.exists_isDominantComponent` — a dominant component exists at every order once a
  cyclic component is reachable.
* `Skeleton.exists_isLowestDominantComponent_of_not_isAcyclicBelow` — a lowest dominant
  component exists at every order once a cyclic component is reachable.
* `Skeleton.pressure_eq_iSup_componentPressure_of_isDrawnRows`,
  `Skeleton.exists_isLowestDominantComponent_of_isDrawnRows`,
  `Skeleton.pressure_eq_bot_of_isAcyclicBelow_of_isDrawnRows` — the pressure at drawn rows on
  a productive skeleton as the supremum of its component pressures, a lowest dominant component, and
  the acyclic case.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reweights or normalises a law: the rows are the
  caller's, the only hypothesis on them is strict positivity (or, in the last reading, that they are
  the rows of a priced law), and the strata are read exactly as defined. No probability
  row is edited and no family of laws is indexed by the order.
* **Every order, of either sign.** The order is an arbitrary real, and the root split of a stratum
  sum used here is the one that holds at every real order: the likelihood of a derivation is a
  finite product of strictly positive values, which factors whatever the sign of the order.
* **Branching components are not excluded.** A production may keep any number of occurrences inside
  its own component; the offspring of a production is its whole reference multiset and the bound is
  over the size profiles of that offspring. Nothing reads the period of the in-component dependency
  graph, which counts the steps of a closed walk and ignores the subtrees hanging off it, and this
  file does not import that layer.
* **The supremum is over a finite index and is attained.** The cyclic components form a finite type,
  so the supremum of the component growth rates over the components a start reaches is attained as
  soon as the index is nonempty, which is exactly the failure of acyclicity below the start. No
  decision procedure for dominance is used or available.
* **The induction is on the condensation.** The well-founded relation is "strictly
  below": a rule reaches it and it lies outside the rule's component. A rule whose component is
  acyclic references only rules strictly below it, which is what makes the descent legitimate.
* **Constants are built, not chosen.** The uniform bound on the strata of finitely many rules is
  assembled from one common threshold past which each rule's strata are under the exponential, plus
  the finitely many earlier strata divided by the exponential; finiteness of a stratum sum is what
  makes that sum finite.

## Scope

Not proved here: that a lowest dominant component is unique — two incomparable ones may both be
lowest; anything about the sizes at which a stratum is positive, about completed returns, spans or
occupied residues, or about convergence of the strata along a set of sizes; any closed form for a
component growth rate, and any relation to a spectral radius, a component radius or a discovery
exponent; any smoothness of the growth rate in the order. The bound built here is not sharp and
nothing is claimed about its constants. No witness grammar is built.

## Tags

derivation strata, growth rate, cyclic component, condensation, dominant component, offspring size
profile
-/
@[expose] public section

open scoped ENNReal

open ExpGrowth Filter

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The strata of one size are finite -/

omit [DecidableEq V] in
/-- **A stratum sum is finite.** Only finitely many derivations have a given size, and at
strictly positive rows each carries a finite factor at every order. -/
theorem strataSum_ne_top_of_isPositiveLaw {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (T : V)
    (n : ℕ) (β : ℝ) : G.strataSum Q T n β ≠ ⊤ := by
  classical
  have hfin : ({τ : G.Derivation T | DerivationLaw.nodeCount τ ≤ n}).Finite :=
    Set.finite_coe_iff.mp (DerivationSizeCount.instFiniteDerivLe G T n)
  rw [G.strataSum_eq Q T n β, tsum_eq_sum (s := hfin.toFinset) ?_]
  · refine ENNReal.sum_ne_top.mpr fun τ _ => ?_
    by_cases h : DerivationLaw.nodeCount τ = n
    · rw [if_pos h]
      exact ENNReal.ofReal_rpow_ne_top (RootConditioning.prob_pos hQ τ) β
    · rw [if_neg h]
      exact ENNReal.zero_ne_top
  · intro τ hτ
    rw [if_neg]
    intro h
    exact hτ (hfin.mem_toFinset.mpr (le_of_eq h))

/-! ### A uniform exponential bound over finitely many rules -/

omit [DecidableEq V] in
/-- **A uniform exponential bound on the strata of finitely many rules.** At a rate strictly above
the growth rate of every rule of a finite set of rules, one finite constant bounds every stratum of
every rule of the set against the exponential of the rate. Here `Q` is strictly positive. -/
theorem exists_const_strataSum_le {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (β b : ℝ)
    (W : Finset V) (h : ∀ T ∈ W, G.pressure Q T β < (b : EReal)) :
    ∃ K : ℝ≥0∞, 1 ≤ K ∧ K ≠ ⊤ ∧ ∀ T ∈ W, ∀ m : ℕ,
      G.strataSum Q T m β ≤ K * ENNReal.ofReal (Real.exp (b * m)) := by
  classical
  have hexp : ∀ m : ℕ, ENNReal.ofReal (Real.exp (b * m)) ≠ 0 := fun m =>
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hev : ∀ᶠ m : ℕ in atTop, ∀ T ∈ W,
      G.strataSum Q T m β ≤ ENNReal.ofReal (Real.exp (b * m)) := by
    refine (Filter.eventually_all_finset W).mpr fun T hT => ?_
    have hlt := eventually_le_exp (u := fun m => G.strataSum Q T m β)
      ((G.pressure_eq Q T β) ▸ h T hT)
    filter_upwards [hlt] with m hm
    rwa [ExpGrowth.exp_coe_mul_natCast] at hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨1 + ∑ T ∈ W, ∑ m ∈ Finset.range N,
      G.strataSum Q T m β / ENNReal.ofReal (Real.exp (b * m)), self_le_add_right 1 _, ?_,
    fun T hT m => ?_⟩
  · refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr fun U _ => ?_⟩
    exact ENNReal.sum_ne_top.mpr fun j _ =>
      ENNReal.div_ne_top (strataSum_ne_top_of_isPositiveLaw hQ U j β) (hexp j)
  · rcases lt_or_ge m N with hmN | hmN
    · have hle : G.strataSum Q T m β / ENNReal.ofReal (Real.exp (b * m))
          ≤ 1 + ∑ U ∈ W, ∑ j ∈ Finset.range N,
            G.strataSum Q U j β / ENNReal.ofReal (Real.exp (b * j)) := by
        refine le_trans ?_ (self_le_add_left _ _)
        refine le_trans (Finset.single_le_sum (f := fun j : ℕ => G.strataSum Q T j β /
          ENNReal.ofReal (Real.exp (b * j))) (fun _ _ => zero_le) (Finset.mem_range.mpr hmN)) ?_
        exact Finset.single_le_sum (f := fun U : V => ∑ j ∈ Finset.range N,
          G.strataSum Q U j β / ENNReal.ofReal (Real.exp (b * j))) (fun _ _ => zero_le) hT
      calc G.strataSum Q T m β
          = G.strataSum Q T m β / ENNReal.ofReal (Real.exp (b * m)) *
              ENNReal.ofReal (Real.exp (b * m)) :=
            (ENNReal.div_mul_cancel (hexp m) ENNReal.ofReal_ne_top).symm
        _ ≤ _ := by gcongr ?_ * _
    · refine (hN m hmN T hT).trans ?_
      calc ENNReal.ofReal (Real.exp (b * m))
          = 1 * ENNReal.ofReal (Real.exp (b * m)) := (one_mul _).symm
        _ ≤ _ := by gcongr ?_ * _; exact self_le_add_right 1 _

end Skeleton

/-! ### Counting the size profiles of an offspring tuple -/

namespace OffspringProfile

variable {ι : Type*} [Fintype ι]

/-- **An offspring tuple bounded factor by factor is bounded by a polynomial times the
exponential.** If every factor of the offspring is under one constant times the exponential of a
rate at its own size, the sum over the size profiles totalling `m` of the product of the factors is
under the number of profiles — a polynomial in `m` — times the constant to the size of the offspring
times the exponential of the rate at `m`. -/
theorem tsum_profile_le (m : ℕ) (g : ι → ℕ → ℝ≥0∞) (K : ℝ≥0∞) (b : ℝ)
    (hg : ∀ i j, g i j ≤ K * ENNReal.ofReal (Real.exp (b * j))) :
    ∑' f : {f : ι → ℕ // ∑ i, f i = m}, ∏ i, g i (f.val i)
      ≤ ((m : ℝ≥0∞) + 1) ^ Fintype.card ι *
          (K ^ Fintype.card ι * ENNReal.ofReal (Real.exp (b * m))) := by
  classical
  have hterm : ∀ f : {f : ι → ℕ // ∑ i, f i = m}, ∏ i, g i (f.val i)
      ≤ K ^ Fintype.card ι * ENNReal.ofReal (Real.exp (b * m)) := by
    intro f
    have hsum : (∑ i, ((f.val i : ℕ) : ℝ)) = (m : ℝ) := by
      rw [← Nat.cast_sum, f.property]
    refine (Finset.prod_le_prod' (fun i _ => hg i (f.val i))).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum, hsum]
  calc ∑' f : {f : ι → ℕ // ∑ i, f i = m}, ∏ i, g i (f.val i)
      ≤ ∑' _f : {f : ι → ℕ // ∑ i, f i = m},
          K ^ Fintype.card ι * ENNReal.ofReal (Real.exp (b * m)) := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' _q : ι → Fin (m + 1), K ^ Fintype.card ι * ENNReal.ofReal (Real.exp (b * m)) :=
        ENNReal.tsum_comp_le_tsum_of_injective (injective_profileFin m) _
    _ = ((m : ℝ≥0∞) + 1) ^ Fintype.card ι *
          (K ^ Fintype.card ι * ENNReal.ofReal (Real.exp (b * m))) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin]
        norm_cast

end OffspringProfile

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}


/-! ### The growth rate at a rule against the rules it references -/

omit [DecidableEq V] in
/-- **The growth rate at a rule is at most the largest growth rate over the rules it references.** A
derivation from the rule is one production applied to an offspring tuple of derivations of the
referenced rules whose sizes add up to one less, so a stratum sum of the rule is a sum, over the
size profiles of an offspring tuple, of products of strata of the referenced rules: the profiles are
polynomially many and the products carry the referenced rules' rate, so nothing above that rate
survives. Here `Q` is strictly positive. -/
theorem pressure_le_iSup_refs {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (s : V) (β : ℝ) :
    G.pressure Q s β ≤ ⨆ T ∈ {T : V | Refs G s T}, G.pressure Q T β := by
  classical
  by_contra hcon
  obtain ⟨b, hbA, hbX⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hcon)
  have hWmem : ∀ T ∈ Finset.univ.filter fun T => Refs G s T, G.pressure Q T β < (b : EReal) := by
    intro T hT
    have hrefs : Refs G s T := (Finset.mem_filter.mp hT).2
    exact lt_of_le_of_lt (le_iSup₂ (f := fun T (_ : T ∈ {T : V | Refs G s T}) =>
      G.pressure Q T β) T hrefs) hbA
  obtain ⟨K, h1K, hKtop, hKb⟩ := exists_const_strataSum_le hQ β b _ hWmem
  set κ : ℕ := Finset.univ.sup fun p : G.Production s => Fintype.card ((T : V) × Fin (G.mult s p T))
    with hκ
  set C : ℝ≥0∞ := (∑ p : G.Production s, ENNReal.ofReal (Q s p) ^ β) * K ^ κ *
    ENNReal.ofReal (Real.exp (-b)) with hC
  have hCtop : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun p _ =>
      ENNReal.ofReal_rpow_ne_top (hQ s p) β) ?_) ENNReal.ofReal_ne_top
    exact ENNReal.pow_ne_top hKtop
  have hbnd : ∀ n : ℕ, 1 ≤ n → G.strataSum Q s n β
      ≤ C * ((n : ℝ≥0∞) ^ κ * ENNReal.ofReal (Real.exp (b * n))) := by
    intro n hn
    rw [SelfLoopCensus.strataSum_root_split Q (fun T q => (hQ T q).le) β hn, hC]
    have hstep : ∀ p : G.Production s,
        ENNReal.ofReal (Q s p) ^ β *
            ∑' f : {f : ((T : V) × Fin (G.mult s p T)) → ℕ // ∑ i, f i = n - 1},
              ∏ i, G.strataSum Q i.1 (f.val i) β
          ≤ ENNReal.ofReal (Q s p) ^ β *
              ((n : ℝ≥0∞) ^ κ * (K ^ κ * (ENNReal.ofReal (Real.exp (b * n)) *
                ENNReal.ofReal (Real.exp (-b))))) := by
      intro p
      have hfac : ∀ (i : (T : V) × Fin (G.mult s p T)) (j : ℕ),
          G.strataSum Q i.1 j β ≤ K * ENNReal.ofReal (Real.exp (b * j)) := by
        intro i j
        refine hKb i.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, ?_⟩⟩) j
        exact (Nat.lt_of_le_of_lt (Nat.zero_le i.2.val) i.2.isLt).ne'
      have hcast : ((n - 1 : ℕ) : ℝ≥0∞) + 1 = (n : ℝ≥0∞) := by
        have hn' : n - 1 + 1 = n := by omega
        rw [← hn']
        push_cast
        ring
      have hexp : ENNReal.ofReal (Real.exp (b * ((n - 1 : ℕ) : ℝ)))
          = ENNReal.ofReal (Real.exp (b * n)) * ENNReal.ofReal (Real.exp (-b)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have h1n : (1 : ℕ) ≤ n := hn
          push_cast [Nat.cast_sub h1n]
          ring
        rw [hc1]
        ring
      have hn1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
      have hcκ : Fintype.card ((T : V) × Fin (G.mult s p T)) ≤ κ :=
        Finset.le_sup (f := fun q : G.Production s => Fintype.card ((T : V) × Fin (G.mult s q T)))
          (Finset.mem_univ p)
      have hinner : ∑' f : {f : ((T : V) × Fin (G.mult s p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, G.strataSum Q i.1 (f.val i) β
          ≤ (n : ℝ≥0∞) ^ κ * (K ^ κ * (ENNReal.ofReal (Real.exp (b * n)) *
              ENNReal.ofReal (Real.exp (-b)))) := by
        refine (OffspringProfile.tsum_profile_le (n - 1)
          (fun (i : (T : V) × Fin (G.mult s p T)) (j : ℕ) => G.strataSum Q i.1 j β) K b
          hfac).trans ?_
        rw [hcast, hexp]
        exact mul_le_mul (pow_le_pow_right' hn1 hcκ)
          (mul_le_mul (pow_le_pow_right' h1K hcκ) le_rfl (zero_le) (zero_le)) (zero_le) (zero_le)
      exact mul_le_mul le_rfl hinner (zero_le) (zero_le)
    refine (Finset.sum_le_sum fun p _ => hstep p).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    ring
  refine absurd ?_ (not_le.mpr hbX)
  rw [G.pressure_eq Q s β]
  have hpoly : expGrowthSup (fun n : ℕ => (n : ℝ≥0∞) ^ κ) ≤ 0 := by
    refine PolynomialExpGrowth.expGrowthSup_le_zero_of_le_poly ENNReal.one_ne_top κ fun n => ?_
    rw [one_mul]
    exact ENNReal.pow_le_pow_left (self_le_add_right _ _)
  have hexpfun : (fun n : ℕ => ENNReal.ofReal (Real.exp (b * n)))
      = fun n : ℕ => ((b : EReal) * (n : ℕ)).exp := by
    funext n
    rw [ExpGrowth.exp_coe_mul_natCast]
  have hexpsup : expGrowthSup (fun n : ℕ => ENNReal.ofReal (Real.exp (b * n))) = (b : EReal) := by
    rw [hexpfun]
    exact expGrowthSup_exp
  refine le_trans (expGrowthSup_le_of_eventually_le (b := C)
    (v := (fun n : ℕ => (n : ℝ≥0∞) ^ κ) * fun n : ℕ => ENNReal.ofReal (Real.exp (b * n)))
    hCtop (eventually_atTop.mpr ⟨1, fun n hn => hbnd n hn⟩)) ?_
  refine le_trans (expGrowthSup_mul_le (Or.inr ?_) (Or.inr ?_)) ?_
  · rw [hexpsup]
    exact EReal.coe_ne_top b
  · rw [hexpsup]
    exact EReal.coe_ne_bot b
  · rw [hexpsup]
    exact le_of_le_of_eq (add_le_add_left hpoly _) (zero_add _)



/-! ### The growth rate from a start against the components it reaches -/

/-- The rules a reached rule reaches are reached by the reaching rule. -/
theorem downClosure_subset_of_reach {R T : V} (h : Condensation.ReachByStep G R T) :
    Condensation.downClosure G T ⊆ Condensation.downClosure G R := by
  intro U hU
  rcases (mem_downClosure G T U).mp hU with rfl | hTU
  · exact (mem_downClosure G R U).mpr (Or.inr h)
  · exact (mem_downClosure G R U).mpr (Or.inr (h.trans hTU))

/-- **The growth rate from a start is at most the largest component growth rate it reaches.** Going
up the condensation: at a rule whose component is cyclic the component itself supplies the bound,
and at a rule whose component is acyclic every rule it references lies strictly below it, where the
bound is already available. Here `Q` is strictly positive. -/
theorem pressure_le_iSup_componentPressure {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (s : V) (β : ℝ) :
    G.pressure Q s β ≤ ⨆ C ∈ {C : G.CycComponent | ∃ R ∈ C.1, R ∈ Condensation.downClosure G s},
      G.componentPressure Q C β := by
  classical
  refine strictlyBelow_induction G (P := fun R => G.pressure Q R β ≤
    ⨆ C ∈ {C : G.CycComponent | ∃ T ∈ C.1, T ∈ Condensation.downClosure G R}, G.componentPressure Q
        C β) ?_ s
  intro R ih
  by_cases hac : IsAcyclicComponent G R
  · refine le_trans (pressure_le_iSup_refs hQ R β) (iSup₂_le fun T hT => ?_)
    have hreach : Condensation.ReachByStep G R T := Relation.TransGen.single (r := Refs G) hT
    have hbelow : StrictlyBelow G T R := by
      refine ⟨hreach, fun hmem => hac.2 ?_⟩
      have hTR : T = R := Finset.mem_singleton.mp (hac.1 ▸ hmem)
      have hrefs : Condensation.Refs G R T := hT
      rwa [hTR] at hrefs
    refine le_trans (ih T hbelow) (iSup₂_le fun C hC => ?_)
    obtain ⟨U, hUC, hUT⟩ := hC
    exact le_iSup₂ (f := fun C (_ : C ∈ {C : G.CycComponent | ∃ T ∈ C.1, T ∈
        Condensation.downClosure G R}) =>
      G.componentPressure Q C β) C ⟨U, hUC, downClosure_subset_of_reach hreach hUT⟩
  · refine le_trans (pressure_le_componentPressure Q (C := ⟨component G R, ?_⟩)
      (mem_component_self G R) β) ?_
    · exact (mem_cycComponents G _).mpr ⟨R, hac, rfl⟩
    · exact le_iSup₂ (f := fun C (_ : C ∈ {C : G.CycComponent | ∃ T ∈ C.1, T ∈
          Condensation.downClosure G R}) =>
        G.componentPressure Q C β) _
        ⟨R, mem_component_self G R, (mem_downClosure G R R).mpr (Or.inl rfl)⟩

/-- **The growth rate from a start is the largest component growth rate it reaches.** Here `Q` is
strictly positive and every rule has a complete derivation. -/
theorem pressure_eq_iSup_componentPressure {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (habs : G.Absorbing) (s : V) (β : ℝ) :
    G.pressure Q s β = ⨆ C ∈ {C : G.CycComponent | ∃ R ∈ C.1, R ∈ Condensation.downClosure G s},
      G.componentPressure Q C β :=
  le_antisymm (pressure_le_iSup_componentPressure hQ s β)
    (iSup₂_le fun _ hC => componentPressure_le_pressure hQ habs hC β)

/-- **No reachable cyclic component leaves the growth rate at the bottom value.** Here `Q` is
strictly positive and every rule has a complete derivation. -/
theorem pressure_eq_bot_of_isAcyclicBelow {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (habs : G.Absorbing) {s : V} (h : IsAcyclicBelow G s) (β : ℝ) :
    G.pressure Q s β = ⊥ := by
  rw [pressure_eq_iSup_componentPressure hQ habs s β]
  refine le_bot_iff.mp (iSup₂_le fun C hC => ?_)
  obtain ⟨T, hTC, hTs⟩ := hC
  exact absurd (h T hTs) (CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hTC)

/-- **A dominant component exists at every order once a cyclic component is reachable.** The growth
rate from the start is a supremum over a finite set of components, nonempty exactly when a cyclic
component is reachable, so it is attained. Here `Q` is strictly positive and every rule has a
complete derivation. -/
theorem exists_isDominantComponent {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing)
    {s : V} (h : ¬ IsAcyclicBelow G s) (β : ℝ) :
    ∃ C : G.CycComponent, G.IsDominantComponent Q s C β := by
  classical
  obtain ⟨R, hRs, hR⟩ : ∃ R ∈ Condensation.downClosure G s, ¬ IsAcyclicComponent G R := by
    by_contra hcon
    exact h fun R hR => not_not.mp fun hn => hcon ⟨R, hR, hn⟩
  have hC0 : component G R ∈ cycComponents G := (mem_cycComponents G _).mpr ⟨R, hR, rfl⟩
  have hne : Nonempty {C : G.CycComponent // C ∈ {C : G.CycComponent | ∃ T ∈ C.1, T ∈
      Condensation.downClosure G
      s}} :=
    ⟨⟨⟨component G R, hC0⟩, ⟨R, mem_component_self G R, hRs⟩⟩⟩
  obtain ⟨D, hD⟩ := Finite.exists_max
    fun C : {C : G.CycComponent // C ∈ {C : G.CycComponent | ∃ T ∈ C.1, T ∈ Condensation.downClosure
        G s}} =>
      G.componentPressure Q C.1 β
  refine ⟨D.1, D.2, ?_⟩
  rw [pressure_eq_iSup_componentPressure hQ habs s β]
  exact le_antisymm
    (le_iSup₂ (f := fun C (_ : C ∈ {C : G.CycComponent | ∃ T ∈ C.1, T ∈ Condensation.downClosure G
        s}) =>
      G.componentPressure Q C β) D.1 D.2)
    (iSup₂_le fun E hE => hD ⟨E, hE⟩)

/-! ### The component reading of the growth rate from a start -/

/-- **A lowest dominant component exists once a cyclic component is reachable.** At strictly
positive rows on a skeleton where every rule has a complete derivation, from a start below which
some component is cyclic, a lowest dominant component exists at every order. -/
theorem exists_isLowestDominantComponent_of_not_isAcyclicBelow {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing) {s : V}
    (h : ¬ IsAcyclicBelow G s) (β : ℝ) :
    ∃ C : G.CycComponent, G.IsLowestDominantComponent Q s C β := by
  obtain ⟨C, hC⟩ := exists_isDominantComponent hQ habs h β
  exact exists_isLowestDominantComponent Q s β hC

section

open Topology MeasureTheory
open scoped BigOperators

/-- **The pressure at drawn rows is the largest component pressure reached.** At drawn rows on a
productive skeleton, the pressure from a start `s` at every order `β` is the supremum of the
component pressures over the cyclic components that `s` reaches. -/
theorem pressure_eq_iSup_componentPressure_of_isDrawnRows
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V) (β : ℝ) :
    G.pressure Q s β =
      ⨆ C ∈ {C : G.CycComponent | ∃ R ∈ C.1, R ∈ Condensation.downClosure G s},
        G.componentPressure Q C β :=
  pressure_eq_iSup_componentPressure (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (G.absorbing_iff_productive.mpr hprod) s β

/-- **A lowest dominant component exists at drawn rows.** At drawn rows on a productive skeleton,
from a start `s` below which some component is cyclic, a lowest dominant component exists at every
order `β`. -/
theorem exists_isLowestDominantComponent_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (h : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) (β : ℝ) : ∃ C,
    G.IsLowestDominantComponent Q s C β :=
  exists_isLowestDominantComponent_of_not_isAcyclicBelow (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (G.absorbing_iff_productive.mpr hprod) h β

/-- **The pressure at drawn rows below an acyclic start is `⊥`.** At drawn rows on a productive
skeleton, from a start `s` below which every component is acyclic, the pressure is `⊥` at every
order `β`. -/
theorem pressure_eq_bot_of_isAcyclicBelow_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (h : PricedGrammars.Condensation.IsAcyclicBelow G s) (β : ℝ) : G.pressure Q s β = ⊥ :=
  pressure_eq_bot_of_isAcyclicBelow (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (G.absorbing_iff_productive.mpr hprod) h β

end

end Skeleton

end PricedGrammars
