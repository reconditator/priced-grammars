/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous

/-!
# The census pressure as a function of the order: shape, root and extreme slopes

At a strictly positive proper law `Q` on a productive skeleton with infinitely many derivations
from `s`, the census pressure `𝒫_s(β)` is the maximum of `V_β(μ) = h(μ) + β L(μ)` over the flow
tables `μ` from `s` (`Skeleton.pressure_eq_max_flowValue`). This file reads that maximum as a
function of the order `β`: its shape, its root, and its slopes at `β → ±∞`.

## Main results

* `Skeleton.flowLogMean_neg` — every flow table has `L(μ) < 0`.
* `Skeleton.pressure_root` — `h + D > 0` at every flow table; the pressure is finite, convex,
  continuous and strictly decreasing in `β`; its unique root `β*` lies in `[0, 1]` and equals
  `max_μ h(μ)/(h(μ) + D(μ))`, attained.
* `Skeleton.pressure_extremeRates` — the maximum `ℓ*` and the minimum of `L` over the flow polytope
  exist; for `β > 0`, `ℓ* ≤ 𝒫_s(β)/β ≤ ℓ* + ln(n_max)/β`, so `𝒫_s(β)/β → ℓ*` as `β → ∞`; the mirror
  bounds and limit at `β → −∞` carry `−min L`.
* `Skeleton.flowEntropy_le_log_maxProductions`, `Skeleton.isCompact_flowTables` — the entropy of a
  flow table is at most `ln n_max`, and the flow polytope is compact.

* `Skeleton.flowDivergence_sizeTiltRows_nonneg` — at a flow table `μ` from `s`, the divergence of
  `μ` from the rows of the size tilt of the powered rows `Q^β` is nonnegative (Gibbs), at a `z > 0`
  where the size transform of `Q^β` from `s` is finite.
* `Skeleton.pressure_eq_coe_realPressure_of_infinite` — with `Der(s)` infinite and `Q` strictly
  positive the census pressure is the real number `G.realPressure Q s β`, at every order.

## Modeling decisions

* `Skeleton.maxProductions G s` is the largest number of productions of a rule `R = s` or reachable
  from `s`; the bounds of `Skeleton.pressure_extremeRates` use `Real.log` of it.
* The pressure is read through `Skeleton.realPressure`, which equals the `EReal` pressure at every
  order because the pressure is finite (`Skeleton.pressure_root`, second clause).
* Strict positivity is assumed for `Skeleton.pressure_root` and `Skeleton.pressure_extremeRates`,
  properness for the first only; the root is stated for the pressure itself, not for a separate
  discovery-exponent definition.
* The size tilt is taken of the powered rows `fun R p => Q R p ^ β`, as in
  `Skeleton.flowValue_eq_neg_log_sub_flowDivergence`; at `β = 1` the powered rows are `Q`. The real
  pressure's value at an order where the census pressure is `⊥` or `⊤` is the junk `0`;
  `Skeleton.pressure_eq_coe_realPressure_of_infinite` excludes that case by `Der(s)` infinite.

## Scope

* The limit statements on the most and the least probable derivation of each size
  (`limsup (1/n) ln max_{|τ|=n} Q(τ) = ℓ*` and its mirror) are not in this module.
* The link of the root `β*` with the discovery exponent `Skeleton.discoveryExponent` is not stated
  here.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw Filter Topology

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable {Q : G.ProdFun} {s : V} {μ : (Σ R : V, G.Production R) → ℝ}

/-- Under a strictly positive proper law, an entry equal to one means a single production. -/
lemma subsingleton_production_of_eq_one (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q) {R : V}
    {p : G.Production R} (h : Q R p = 1) : Subsingleton (G.Production R) := by
  classical
  refine ⟨fun a b => ?_⟩
  have key : ∀ q, q ≠ p → False := fun q hq => by
    have h1 : ∑ x ∈ Finset.univ.erase p, Q R x = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun x => Q R x) (Finset.mem_univ p)
      rw [hP.2 R, h] at this
      linarith
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => (hQ R x).le).1 h1 q
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩)
    exact (hQ R q).ne' h2
  by_contra hab
  by_cases ha : a = p
  · exact key b (fun hb => hab (ha.trans hb.symm))
  · exact key a ha

/-- A reference of a production in the support of a flow table has positive row mass. -/
lemma exists_support_of_mult (hμ : IsFlowTable G s μ) {e : Σ R : V, G.Production R}
    (he : μ e ≠ 0) {S : V} (hS : G.mult e.1 e.2 S ≠ 0) : ∃ q : G.Production S, μ ⟨S, q⟩ ≠ 0 := by
  by_contra hno'
  have hno : ∀ q : G.Production S, μ ⟨S, q⟩ = 0 := fun q => by
    by_contra h
    exact hno' ⟨q, h⟩
  have h0 : ∑ p : G.Production S, μ ⟨S, p⟩ = 0 := Finset.sum_eq_zero fun p _ => hno p
  have h1 := hμ.2.2.2 S
  rw [h0] at h1
  have hnn : ∀ f ∈ (Finset.univ : Finset (Σ R : V, G.Production R)),
      0 ≤ μ f * (G.mult f.1 f.2 S : ℝ) := fun f _ => mul_nonneg (hμ.1 f) (Nat.cast_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h1.symm e (Finset.mem_univ e)
  rcases mul_eq_zero.1 this with h | h
  · exact he h
  · exact hS (by exact_mod_cast h)

/-- At a rule `R` with a single production `p`, a rule–production pair whose rule is `R` is the pair
`⟨R, p⟩`. -/
lemma sigma_eq_of_subsingleton {R : V} {p : G.Production R} [Subsingleton (G.Production R)]
    {e : Σ R : V, G.Production R} (h : e.1 = R) : e = ⟨R, p⟩ := by
  obtain ⟨e1, e2⟩ := e
  simp only at h
  subst h
  rw [Subsingleton.elim e2 p]

/-- **Every flow table has negative mean log-probability** at a strictly positive proper law on a
productive skeleton: `L(μ) < 0`. -/
theorem flowLogMean_neg (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q)
    (hμ : IsFlowTable G s μ) : flowLogMean Q μ < 0 := by
  classical
  have hterm : ∀ e, μ e * Real.log (Q e.1 e.2) ≤ 0 := fun e =>
    mul_nonpos_of_nonneg_of_nonpos (hμ.1 e)
      (Real.log_nonpos (hQ _ _).le (PoweredComponent.apply_le_one hP _))
  have hle : flowLogMean Q μ ≤ 0 := Finset.sum_nonpos fun e _ => hterm e
  refine lt_of_le_of_ne hle fun hzero => ?_
  have hall : ∀ e, μ e ≠ 0 → Q e.1 e.2 = 1 := fun e he => by
    have := (Finset.sum_eq_zero_iff_of_nonpos fun e _ => hterm e).1 hzero e (Finset.mem_univ e)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h he
    · exact Real.eq_one_of_pos_of_log_eq_zero (hQ _ _) h
  -- the rules carrying mass have a single production
  let A : V → Prop := fun R => ∃ e : Σ R : V, G.Production R, e.1 = R ∧ μ e ≠ 0
  have hsub : ∀ R, A R → Subsingleton (G.Production R) := by
    rintro R ⟨e, rfl, he⟩
    exact subsingleton_production_of_eq_one hQ hP (hall e he)
  -- derivations from a rule carrying mass all have the same size
  have huniq : ∀ {R : V}, A R → ∀ τ τ' : G.Derivation R, nodeCount τ = nodeCount τ' := by
    intro R hA τ
    induction τ with
    | @node R p ch ih =>
      intro τ'
      cases τ' with
      | node p' ch' =>
        have := hsub R hA
        have hpp : p = p' := Subsingleton.elim _ _
        subst hpp
        have hμp : μ ⟨R, p⟩ ≠ 0 := by
          obtain ⟨e, he1, he⟩ := hA
          rwa [← sigma_eq_of_subsingleton (p := p) he1]
        rw [nodeCount_node, nodeCount_node]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc : G.mult R p c.1 ≠ 0 := by
          have := c.2.pos
          omega
        obtain ⟨q, hq⟩ := exists_support_of_mult hμ (e := ⟨R, p⟩) hμp hc
        exact ih c.1 c.2 ⟨⟨c.1, q⟩, rfl, hq⟩ (ch' c.1 c.2)
  -- sizes
  have hchoice : ∀ R, G.Derivation R := fun R =>
    (G.nonempty_derivation_of_isProductive (hprod R)).some
  let σ : V → ℕ := fun R => nodeCount (hchoice R)
  have hrec : ∀ e : Σ R : V, G.Production R, μ e ≠ 0 →
      ∑ S, (G.mult e.1 e.2 S : ℝ) * (σ S : ℝ) = (σ e.1 : ℝ) - 1 := by
    intro e he
    have hA : A e.1 := ⟨e, rfl, he⟩
    have h1 : nodeCount (Derivation.node e.2 (fun U _ => hchoice U)) = σ e.1 :=
      huniq hA _ _
    rw [nodeCount_node, Fintype.sum_sigma] at h1
    have h2 : ∑ U, ∑ i : Fin (G.mult e.1 e.2 U), nodeCount (hchoice U)
        = ∑ U, G.mult e.1 e.2 U * σ U := by
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h2] at h1
    have h3 : (1 : ℝ) + ∑ U, (G.mult e.1 e.2 U : ℝ) * (σ U : ℝ) = (σ e.1 : ℝ) := by
      exact_mod_cast h1
    linarith
  -- the flow identity weighted by the sizes
  have hflow : ∑ S, flowRowMass μ S * (σ S : ℝ)
      = ∑ e, μ e * ∑ S, (G.mult e.1 e.2 S : ℝ) * (σ S : ℝ) := by
    calc ∑ S, flowRowMass μ S * (σ S : ℝ)
        = ∑ S, (∑ e, μ e * (G.mult e.1 e.2 S : ℝ)) * (σ S : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [flowRowMass, hμ.2.2.2 S]
      _ = ∑ S, ∑ e, μ e * ((G.mult e.1 e.2 S : ℝ) * (σ S : ℝ)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e, ∑ S, μ e * ((G.mult e.1 e.2 S : ℝ) * (σ S : ℝ)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
  have hR : ∑ e, μ e * ∑ S, (G.mult e.1 e.2 S : ℝ) * (σ S : ℝ)
      = ∑ e, μ e * (σ e.1 : ℝ) - 1 := by
    have : ∀ e, μ e * ∑ S, (G.mult e.1 e.2 S : ℝ) * (σ S : ℝ)
        = μ e * (σ e.1 : ℝ) - μ e := fun e => by
      by_cases he : μ e = 0
      · simp [he]
      · rw [hrec e he]; ring
    rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_sub_distrib, hμ.2.1]
  have hL : ∑ e, μ e * (σ e.1 : ℝ) = ∑ S, flowRowMass μ S * (σ S : ℝ) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [flowRowMass, Finset.sum_mul]
  linarith

/-- The entropy of a nonnegative table is nonnegative. -/
lemma flowEntropy_nonneg (hμ : ∀ e, 0 ≤ μ e) : 0 ≤ flowEntropy μ := by
  unfold flowEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun e _ => ?_
  by_cases h0 : μ e = 0
  · simp [h0]
  · have hpos : 0 < μ e := lt_of_le_of_ne (hμ e) (Ne.symm h0)
    have hle : μ e ≤ flowRowMass μ e.1 := by
      obtain ⟨R, p⟩ := e
      exact Finset.single_le_sum (f := fun q : G.Production R => μ ⟨R, q⟩)
        (fun q _ => hμ ⟨R, q⟩) (Finset.mem_univ p)
    have hr : μ e / flowRowMass μ e.1 ≤ 1 := (div_le_one (hpos.trans_le hle)).2 hle
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos (div_nonneg hpos.le
      (hpos.trans_le hle).le) hr)

/-- Entropy plus divergence is minus the mean log-probability. -/
lemma flowEntropy_add_flowDivergence (Q : G.ProdFun) (μ : (Σ R : V, G.Production R) → ℝ) :
    flowEntropy μ + flowDivergence Q μ = -flowLogMean Q μ := by
  rw [flowDivergence_eq_neg_flowEntropy_sub_flowLogMean]; ring

/-- **The shape of the pressure and its root.** On a productive skeleton at a strictly positive
proper law with infinitely many derivations from `s`: `h + D > 0` at every flow table; the pressure
is finite, convex, continuous and strictly decreasing in the order; and its unique root `β*` lies in
`[0, 1]` and equals `max h/(h + D)` over the flow tables, attained. -/
theorem pressure_root (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q)
    (hinf : Infinite (G.Derivation s)) :
    (∀ μ, IsFlowTable G s μ → 0 < flowEntropy μ + flowDivergence Q μ) ∧
    (∀ β, G.pressure Q s β = ((G.realPressure Q s β : ℝ) : EReal)) ∧
    ConvexOn ℝ Set.univ (G.realPressure Q s) ∧ Continuous (G.realPressure Q s) ∧
    StrictAnti (G.realPressure Q s) ∧
    ∃ βs : ℝ, 0 ≤ βs ∧ βs ≤ 1 ∧ (∀ β, G.pressure Q s β = 0 ↔ β = βs) ∧
      (∃ μ, IsFlowTable G s μ ∧
        βs = flowEntropy μ / (flowEntropy μ + flowDivergence Q μ)) ∧
      ∀ ν, IsFlowTable G s ν → flowEntropy ν / (flowEntropy ν + flowDivergence Q ν) ≤ βs := by
  classical
  have hpos : ∀ μ, IsFlowTable G s μ → 0 < flowEntropy μ + flowDivergence Q μ := fun μ hμ => by
    rw [flowEntropy_add_flowDivergence]; exact neg_pos.2 (flowLogMean_neg hprod hQ hP hμ)
  have hex : ∃ μ, IsFlowTable G s μ := by
    by_contra hno
    have := ((pressure_eq_max_flowValue hprod hQ 0 s).2.2.1).1 hno
    exact not_finite_iff_infinite.2 hinf this
  have hatt : ∀ β : ℝ, ∃ μ, IsFlowTable G s μ ∧
      G.pressure Q s β = ((flowValue Q β μ : ℝ) : EReal) := fun β =>
    (pressure_eq_max_flowValue hprod hQ β s).2.1 hex
  choose μb hμb heq using hatt
  have hreal : ∀ β, G.realPressure Q s β = flowValue Q β (μb β) := fun β => by
    rw [realPressure_apply, heq β, EReal.toReal_coe]
  have hcoe : ∀ β, G.pressure Q s β = ((G.realPressure Q s β : ℝ) : EReal) := fun β => by
    rw [hreal, heq β]
  have hle : ∀ β μ, IsFlowTable G s μ → flowValue Q β μ ≤ G.realPressure Q s β := fun β μ hμ => by
    have h1 := (pressure_eq_max_flowValue hprod hQ β s).1 μ hμ
    rw [hcoe β] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hV : ∀ β μ, flowValue Q β μ = flowEntropy μ + β * flowLogMean Q μ := fun _ _ => rfl
  have hconv : ConvexOn ℝ Set.univ (G.realPressure Q s) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hle x (μb (a * x + b * y)) (hμb _)) ha
    have h2 := mul_le_mul_of_nonneg_left (hle y (μb (a * x + b * y)) (hμb _)) hb
    rw [hreal, hV]
    rw [hV] at h1 h2
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith
  have hanti : StrictAnti (G.realPressure Q s) := by
    intro β β' hlt
    have h1 := hle β (μb β') (hμb β')
    have hL := flowLogMean_neg hprod hQ hP (hμb β')
    rw [hreal β', hV]
    rw [hV] at h1
    nlinarith
  have hcont : Continuous (G.realPressure Q s) :=
    continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have h0 : 0 ≤ G.realPressure Q s 0 := by
    rw [hreal, hV]
    simpa using flowEntropy_nonneg (hμb 0).1
  have h1 : G.realPressure Q s 1 ≤ 0 := by
    rw [hreal, hV]
    have hD : 0 ≤ flowDivergence Q (μb 1) := flowDivergence_nonneg (hμb 1).1
      (fun R _ => ⟨hQ R, hP.2 R⟩)
    have := flowEntropy_add_flowDivergence Q (μb 1)
    linarith
  obtain ⟨βs, ⟨hb0, hb1⟩, hroot⟩ : ∃ β ∈ Set.Icc (0 : ℝ) 1, G.realPressure Q s β = 0 :=
    intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn ⟨h1, h0⟩
  have hiff : ∀ β, G.pressure Q s β = 0 ↔ β = βs := fun β => by
    rw [hcoe β]
    constructor
    · intro h
      exact hanti.injective ((EReal.coe_eq_zero.1 h).trans hroot.symm)
    · rintro rfl
      rw [hroot]; rfl
  have hμs := hμb βs
  have hvs : flowEntropy (μb βs) + βs * flowLogMean Q (μb βs) = 0 := by
    rw [← hV, ← hreal, hroot]
  refine ⟨hpos, hcoe, hconv, hcont, hanti, βs, hb0, hb1, hiff, ⟨μb βs, hμs, ?_⟩, ?_⟩
  · have hL := flowLogMean_neg hprod hQ hP hμs
    rw [flowEntropy_add_flowDivergence, eq_div_iff (by linarith)]
    linarith
  · intro ν hν
    have hL := flowLogMean_neg hprod hQ hP hν
    have h2 := hle βs ν hν
    rw [hroot, hV] at h2
    rw [flowEntropy_add_flowDivergence, div_le_iff₀ (by linarith)]
    linarith


/-- **The largest number of productions of a rule reachable from `s`** (including `s`). -/
noncomputable def maxProductions (G : Skeleton V) (s : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun R => R = s ∨ Condensation.ReachByStep G s R).sup
    fun R => Fintype.card (G.Production R)

lemma card_production_le_maxProductions {R : V} (hR : R = s ∨ Condensation.ReachByStep G s R) :
    Fintype.card (G.Production R) ≤ G.maxProductions s := by
  classical
  unfold maxProductions
  have hmem : R ∈ Finset.univ.filter (fun R => R = s ∨ Condensation.ReachByStep G s R) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ R, hR⟩
  exact Finset.le_sup (f := fun R => Fintype.card (G.Production R)) hmem

/-- The set of flow tables from `s` is compact. -/
lemma isCompact_flowTables : IsCompact {μ : (Σ R : V, G.Production R) → ℝ | IsFlowTable G s μ} := by
  classical
  have hclosed : IsClosed {μ : (Σ R : V, G.Production R) → ℝ | IsFlowTable G s μ} := by
    have h1 : IsClosed {μ : (Σ R : V, G.Production R) → ℝ | ∀ e, 0 ≤ μ e} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
    have h2 : IsClosed {μ : (Σ R : V, G.Production R) → ℝ | ∑ e, μ e = 1} :=
      isClosed_eq (continuous_finsetSum _ fun e _ => continuous_apply e) continuous_const
    have h3 : IsClosed {μ : (Σ R : V, G.Production R) → ℝ |
        ∀ e, μ e ≠ 0 → e.1 = s ∨ Condensation.ReachByStep G s e.1} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun e => ?_
      by_cases h : e.1 = s ∨ Condensation.ReachByStep G s e.1
      · simp [h]
      · simp only [h, imp_false, not_not]
        exact isClosed_eq (continuous_apply e) continuous_const
    have h4 : IsClosed {μ : (Σ R : V, G.Production R) → ℝ |
        ∀ S, ∑ p : G.Production S, μ ⟨S, p⟩ = ∑ e, μ e * (G.mult e.1 e.2 S : ℝ)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun S => isClosed_eq
        (continuous_finsetSum _ fun p _ => continuous_apply _)
        (continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const)
    have := h1.inter (h2.inter (h3.inter h4))
    convert this using 1
    ext μ
    simp [IsFlowTable]
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : (Σ R : V, G.Production R) → ℝ)) (r := 1)).subset
    fun μ hμ => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (hμ.1 e)]
  rw [← hμ.2.1]
  exact Finset.single_le_sum (f := fun e => μ e) (fun e _ => hμ.1 e) (Finset.mem_univ e)

lemma continuous_flowLogMean (Q : G.ProdFun) :
    Continuous (flowLogMean Q : ((Σ R : V, G.Production R) → ℝ) → ℝ) := by
  unfold flowLogMean
  exact continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const

/-- The entropy of a flow table is at most `ln` of the largest number of productions of a rule that
is `s` or reachable from `s`. -/
lemma flowEntropy_le_log_maxProductions (hμ : IsFlowTable G s μ) :
    flowEntropy μ ≤ Real.log (G.maxProductions s) := by
  classical
  have hcardpos : ∀ R : V, 0 < (Fintype.card (G.Production R) : ℝ) := fun R => by
    have := G.nonempty R
    exact_mod_cast Fintype.card_pos
  have hT : ∀ R, flowRowMass μ R ≠ 0 →
      (∀ p, 0 < (fun (R : V) (_ : G.Production R) => ((Fintype.card (G.Production R) : ℝ))⁻¹) R p) ∧
      ∑ p, (fun (R : V) (_ : G.Production R) => ((Fintype.card (G.Production R) : ℝ))⁻¹) R p = 1 :=
    fun R _ => ⟨fun p => inv_pos.2 (hcardpos R), by
      simp [Finset.sum_const, Finset.card_univ, (hcardpos R).ne']⟩
  have hD := flowDivergence_nonneg hμ.1 hT
  have hD' : flowDivergence (fun (R : V) (_ : G.Production R) =>
      ((Fintype.card (G.Production R) : ℝ))⁻¹) μ
      = -flowEntropy μ + ∑ e, μ e * Real.log (Fintype.card (G.Production e.1) : ℝ) := by
    simp only [flowDivergence, flowEntropy, Real.log_inv, sub_neg_eq_add, mul_add,
      Finset.sum_add_distrib, neg_neg]
  have hle : ∑ e, μ e * Real.log (Fintype.card (G.Production e.1) : ℝ)
      ≤ ∑ e, μ e * Real.log (G.maxProductions s) := by
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h0 : μ e = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left ?_ (hμ.1 e)
      exact Real.log_le_log (hcardpos e.1)
        (by exact_mod_cast card_production_le_maxProductions (hμ.2.2.1 e h0))
  rw [← Finset.sum_mul, hμ.2.1, one_mul] at hle
  linarith

/-- At every order, the pressure is attained at a flow table and bounds every flow table's value.
Here `G` is productive, `Q` is strictly positive and `s` has infinitely many derivations. -/
lemma realPressure_attained (hprod : G.Productive) (hQ : G.IsPositiveLaw Q)
    (hinf : Infinite (G.Derivation s)) (β : ℝ) :
    ∃ μ, IsFlowTable G s μ ∧ G.realPressure Q s β = flowValue Q β μ ∧
      ∀ ν, IsFlowTable G s ν → flowValue Q β ν ≤ G.realPressure Q s β := by
  classical
  have hex : ∃ μ, IsFlowTable G s μ := by
    by_contra hno
    exact not_finite_iff_infinite.2 hinf (((pressure_eq_max_flowValue hprod hQ 0 s).2.2.1).1 hno)
  obtain ⟨μ, hμ, heq⟩ := (pressure_eq_max_flowValue hprod hQ β s).2.1 hex
  have hreal : G.realPressure Q s β = flowValue Q β μ := by
    rw [realPressure_apply, heq, EReal.toReal_coe]
  refine ⟨μ, hμ, hreal, fun ν hν => ?_⟩
  have h1 := (pressure_eq_max_flowValue hprod hQ β s).1 ν hν
  rw [heq] at h1
  rw [hreal]
  exact EReal.coe_le_coe_iff.1 h1

/-- **The pressure at the orders `β → ±∞`.** The maximum `ℓ* = max L` and the minimum `min L` of the
mean log-probability over the flow polytope exist; for `β > 0`, `ℓ* ≤ 𝒫_s(β)/β ≤ ℓ* + ln(n_max)/β`,
so `𝒫_s(β)/β → ℓ*` as `β → ∞`; the mirror bounds hold at `β < 0` with `−min L`. Here `G` is
productive, `Q` is strictly positive and the start `s` has infinitely many derivations. -/
theorem pressure_extremeRates (hprod : G.Productive) (hQ : G.IsPositiveLaw Q)
    (hinf : Infinite (G.Derivation s)) :
    (∃ μ, IsFlowTable G s μ ∧ ∀ ν, IsFlowTable G s ν → flowLogMean Q ν ≤ flowLogMean Q μ) ∧
    (∃ μ, IsFlowTable G s μ ∧ ∀ ν, IsFlowTable G s ν → flowLogMean Q μ ≤ flowLogMean Q ν) ∧
    ∀ μM μm, IsFlowTable G s μM → (∀ ν, IsFlowTable G s ν → flowLogMean Q ν ≤ flowLogMean Q μM) →
      IsFlowTable G s μm → (∀ ν, IsFlowTable G s ν → flowLogMean Q μm ≤ flowLogMean Q ν) →
      (∀ β : ℝ, 0 < β → flowLogMean Q μM ≤ G.realPressure Q s β / β ∧
        G.realPressure Q s β / β ≤ flowLogMean Q μM + Real.log (G.maxProductions s) / β) ∧
      Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 (flowLogMean Q μM)) ∧
      (∀ β : ℝ, β < 0 → -flowLogMean Q μm ≤ G.realPressure Q s β / (-β) ∧
        G.realPressure Q s β / (-β)
          ≤ -flowLogMean Q μm + Real.log (G.maxProductions s) / (-β)) ∧
      Tendsto (fun β => G.realPressure Q s β / (-β)) atBot (𝓝 (-flowLogMean Q μm)) := by
  classical
  have hex : ∃ μ, IsFlowTable G s μ := by
    by_contra hno
    exact not_finite_iff_infinite.2 hinf (((pressure_eq_max_flowValue hprod hQ 0 s).2.2.1).1 hno)
  have hne : ({μ | IsFlowTable G s μ} : Set _).Nonempty := hex
  have hcL := (continuous_flowLogMean Q).continuousOn (s := {μ | IsFlowTable G s μ})
  obtain ⟨μM, hμM, hmax⟩ := (isCompact_flowTables (G := G) (s := s)).exists_isMaxOn hne hcL
  obtain ⟨μm, hμm, hmin⟩ := (isCompact_flowTables (G := G) (s := s)).exists_isMinOn hne hcL
  refine ⟨⟨μM, hμM, fun ν hν => hmax hν⟩, ⟨μm, hμm, fun ν hν => hmin hν⟩,
    fun μM' μm' hM' hMmax hm' hmmin => ?_⟩
  have hV : ∀ β μ, flowValue Q β μ = flowEntropy μ + β * flowLogMean Q μ := fun _ _ => rfl
  have hlog : 0 ≤ Real.log (G.maxProductions s) := by
    have := flowEntropy_le_log_maxProductions hM'
    linarith [flowEntropy_nonneg hM'.1]
  -- bounds on the pressure
  have hup : ∀ β : ℝ, 0 < β → G.realPressure Q s β ≤
      β * flowLogMean Q μM' + Real.log (G.maxProductions s) := by
    intro β hβ
    obtain ⟨μ, hμ, hval, -⟩ := realPressure_attained hprod hQ hinf β
    rw [hval, hV]
    have := flowEntropy_le_log_maxProductions hμ
    have := mul_le_mul_of_nonneg_left (hMmax μ hμ) hβ.le
    linarith
  have hlo : ∀ β : ℝ, 0 < β → β * flowLogMean Q μM' ≤ G.realPressure Q s β := by
    intro β hβ
    obtain ⟨-, -, -, hle⟩ := realPressure_attained hprod hQ hinf β
    have := hle μM' hM'
    rw [hV] at this
    linarith [flowEntropy_nonneg hM'.1]
  have hup' : ∀ β : ℝ, β < 0 → G.realPressure Q s β ≤
      β * flowLogMean Q μm' + Real.log (G.maxProductions s) := by
    intro β hβ
    obtain ⟨μ, hμ, hval, -⟩ := realPressure_attained hprod hQ hinf β
    rw [hval, hV]
    have := flowEntropy_le_log_maxProductions hμ
    have := mul_le_mul_of_nonpos_left (hmmin μ hμ) hβ.le
    linarith
  have hlo' : ∀ β : ℝ, β < 0 → β * flowLogMean Q μm' ≤ G.realPressure Q s β := by
    intro β hβ
    obtain ⟨-, -, -, hle⟩ := realPressure_attained hprod hQ hinf β
    have := hle μm' hm'
    rw [hV] at this
    linarith [flowEntropy_nonneg hm'.1]
  have hb1 : ∀ β : ℝ, 0 < β → flowLogMean Q μM' ≤ G.realPressure Q s β / β ∧
      G.realPressure Q s β / β ≤ flowLogMean Q μM' + Real.log (G.maxProductions s) / β := by
    intro β hβ
    refine ⟨(le_div_iff₀ hβ).2 (by linarith [hlo β hβ]), (div_le_iff₀ hβ).2 ?_⟩
    have := hup β hβ
    rw [add_mul, div_mul_cancel₀ _ hβ.ne']
    linarith
  have hb2 : ∀ β : ℝ, β < 0 → -flowLogMean Q μm' ≤ G.realPressure Q s β / (-β) ∧
      G.realPressure Q s β / (-β) ≤ -flowLogMean Q μm' + Real.log (G.maxProductions s) / (-β) := by
    intro β hβ
    have hβ' : 0 < -β := neg_pos.2 hβ
    refine ⟨(le_div_iff₀ hβ').2 (by linarith [hlo' β hβ]), (div_le_iff₀ hβ').2 ?_⟩
    have := hup' β hβ
    rw [add_mul, div_mul_cancel₀ _ hβ'.ne']
    linarith
  refine ⟨hb1, ?_, hb2, ?_⟩
  · have hlim : Tendsto (fun β : ℝ => flowLogMean Q μM' + Real.log (G.maxProductions s) / β)
        atTop (𝓝 (flowLogMean Q μM')) := by
      have h0 : Tendsto (fun β : ℝ => Real.log (G.maxProductions s) / β) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := flowLogMean Q μM')).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ using (hb1 β hβ).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ using (hb1 β hβ).2
  · have hlim : Tendsto (fun β : ℝ => -flowLogMean Q μm' + Real.log (G.maxProductions s) / (-β))
        atBot (𝓝 (-flowLogMean Q μm')) := by
      have h0 : Tendsto (fun β : ℝ => Real.log (G.maxProductions s) / (-β)) atBot (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
      simpa using (tendsto_const_nhds (x := -flowLogMean Q μm')).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with β hβ using (hb2 β hβ).1
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with β hβ using (hb2 β hβ).2

/-- **Gibbs for the size tilt**: at a flow table `μ` from `s` and a start of finite size transform,
the divergence of `μ` from the rows of the size tilt of `Q^β` at `z > 0` is nonnegative. Here `G` is
productive and `Q` strictly positive. -/
theorem flowDivergence_sizeTiltRows_nonneg (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (β : ℝ) {s : V} {μ : (Σ R : V, G.Production R) → ℝ}
    (hμ : IsFlowTable G s μ) {z : ℝ} (hz : 0 < z)
    (hfin : BranchingGap.sizeTransform G (fun R p => Q R p ^ β) z s ≠ ⊤) :
    0 ≤ flowDivergence (G.sizeTiltRows (fun R p => Q R p ^ β) z) μ := by
  have hW : G.IsPositiveLaw (fun R p => Q R p ^ β) := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  refine flowDivergence_nonneg hμ.1 fun R hπ => ?_
  obtain ⟨p, hp⟩ : ∃ p, μ ⟨R, p⟩ ≠ 0 := by
    by_contra h
    exact hπ (Finset.sum_eq_zero fun p _ => by simpa using not_exists.1 h p)
  exact sizeTiltRows_pos_sum_of_reach hprod hW hz hfin (hμ.2.2.1 ⟨R, p⟩ hp)

/-- **The census pressure is real when `Der(s)` is infinite**: at strictly positive rows on a
productive skeleton, `𝒫_s(β) = ↑(realPressure)` at every order `β`. -/
theorem pressure_eq_coe_realPressure_of_infinite (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s : V} (hinf : Infinite (G.Derivation s)) :
    ∀ β : ℝ, G.pressure Q s β = ((G.realPressure Q s β : ℝ) : EReal) := fun β => by
  classical
  obtain ⟨μ, -, h⟩ := (pressure_eq_max_flowValue hprod hQ β s).2.1
    (Classical.byContradiction fun hno => not_finite_iff_infinite.2 hinf
      (((pressure_eq_max_flowValue hprod hQ 0 s).2.2.1).1 hno))
  rw [realPressure_apply, h, EReal.toReal_coe]

end Skeleton

end PricedGrammars
