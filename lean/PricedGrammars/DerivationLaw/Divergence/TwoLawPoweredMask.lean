/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.ComponentPassSolve
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The two-law powered system at two priced laws and at the pricing of a mask

The theory of the two-law powered sums `Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α}` (the file
`TwoLawPoweredSystem`) read at the priced laws:

* at two priced laws (pricing outputs or rows drawn by cut pricings), where both rows are strictly
  positive;
* at the pricing of a mask read from a start, where `P` vanishes on the masked productions of the
  rules the start reaches through kept productions. There `Z^{(0)}(s)` is the `Q`-mass of the
  derivations `P` reaches, at most one, and equal to one exactly when no derivation from `s`
  applies a masked production.

## Main results

* `Skeleton.maskLaw_pos_of_mem` — on a rule the start reaches through kept productions, the
  pricing of the mask is positive on every kept production.
* `Skeleton.mem_reachSet_maskSub_iff_usedReaches` — reach in the masked skeleton of a kept set is
  reach in the skeleton along kept productions.
* `Skeleton.Derivation.mem_of_prob_pos_of_maskReach`,
  `Skeleton.Derivation.prob_pos_of_mem_of_maskReach` — for any family of productions, at rows that
  are nonnegative, vanish off the family and are positive on it at the rules the start reaches along
  the family, a derivation from such a rule has positive probability exactly when it applies only
  productions of the family.
* `Skeleton.twoLawPoweredSum_zero_eq_one_iff` — `Z^{(0)}(s) = 1` exactly when every derivation
  has positive `P`-probability.
* `Skeleton.twoLawPoweredSum_zero_eq_one_iff_of_maskPricing` — at the pricing of a mask and
  a priced second law, `Z^{(0)}(s) = 1` exactly when every derivation from `s` applies only kept
  productions.

At two priced laws, and at orders `α ≥ 0` at the pricing of a mask, the rest of the theory is the
general one of `TwoLawPoweredSystem` (`Skeleton.twoLawPoweredStep_twoLawPoweredSum`,
`Skeleton.twoLawPoweredSum_one`, `Skeleton.convexOn_log_twoLawPoweredSum`, …) applied
to the drawn rows, which are proper, subcritical and strictly positive
(`Skeleton.isProperLaw_of_isDrawnRows`, `Skeleton.isSubcriticalLaw_of_isDrawnRows`,
`Skeleton.isPositiveLaw_of_isDrawnRows`, in
`PricedGrammars.Pricing.ComponentPassSolve`).

## Modeling decisions

* **Reach along a family, on the skeleton itself.** The two derivation lemmas read the rules the
  start reaches through the productions of an arbitrary family `A` as `CountFlow.UsedReaches` on `G`
  along `A`; no masked skeleton is formed, so `A` may keep nothing at a rule. The pricing of a
  mask is formed on the masked skeleton and takes a kept set; there the two readings of reach agree
  (`Skeleton.mem_reachSet_maskSub_iff_usedReaches`).
* **The positivity of the mask's pricing is read off the rows.** On a rule the start reaches
  through kept productions the rows are `m_p·Γ̄(R)/(n_R·Γ̄(p))` on kept productions and `0` off
  them; since they sum to one, the from-zero solve `Γ̄(R)` is nonzero, and it is nonnegative, so
  every kept production has positive probability. No property of the from-zero solve beyond its sign
  is used.

## Scope

The second law is strictly positive throughout. The rows of `P` at rules the start does not reach
through kept productions are arbitrary proper subcritical rows; nothing about them is read beyond
properness. The pricing of a mask is read only at a kept set (a mask keeping a production at every
rule); a mask emptying a rule has no masked skeleton and no pricing here.

## Tags

Rényi divergence, powered sum, mask, kept productions
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open Filter Set

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The pricing of a mask: which derivations it reaches -/

omit [DecidableEq V] in
/-- **The pricing of a mask is positive on the kept productions of the rules the start reaches.**
Let `P` be proper rows on a skeleton, equal to the pricing of the mask `A` (a kept set) at a
positive charge `γ` and mask shares `m` on every rule the start reaches through kept productions.
Then `P(p|R) > 0` at every such rule `R` and every kept production `p`. -/
theorem maskLaw_pos_of_mem {s : V} {A : G.KeptSet}
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {m : ∀ R, (G.maskSub A).Production R → ℝ}
    (hm : G.IsMaskShare A m) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {R : V} (hR : R ∈ (G.maskSub A).reachSet s) {p : G.Production R} (hp : p ∈ A R) :
    0 < P R p := by
  have hγ' : ∀ U (q : (G.maskSub A).Production U), 0 ≤ G.maskCharge γ A U q :=
    fun U q => (hγ U q.1).le
  have hm' : ∀ U (q : (G.maskSub A).Production U), 0 ≤ G.maskSubShares A m U q := fun U q => by
    rw [maskSubShares_apply]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hm.1 U q).le
  have hW0 : ∀ T, 0 ≤ G.maskChargedLfp γ A m T := fun T =>
    ChargedLfp.chargedLfp_nonneg (G := G.maskSub A) hγ' hm' T
  have hw : ∀ q : G.Production R,
      0 < G.prodChargeFun γ (G.maskChargedLfp γ A m) R q := fun q =>
    ChargedSolveDynamics.prodCharge_pos hγ hW0 q
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have hform : ∀ (q : G.Production R) (hq : q ∈ A R), P R q = m R ⟨q,
      hq⟩ * G.maskChargedLfp γ A m R
      / ((G.n R : ℝ) * G.prodChargeFun γ (G.maskChargedLfp γ A m) R q) :=
    fun q hq => by rw [hPA R hR q, maskLaw_eq_of_mem γ A m hq]
  have hWpos : 0 < G.maskChargedLfp γ A m R := by
    refine lt_of_le_of_ne (hW0 R) fun h0 => ?_
    have hzero : ∀ q : G.Production R, P R q = 0 := by
      intro q
      by_cases hq : q ∈ A R
      · rw [hform q hq, ← h0, mul_zero, zero_div]
      · rw [hPA R hR q]
        exact G.maskExtend_of_notMem A _ hq
    have h1 := hPp.2 R
    rw [Finset.sum_congr rfl fun q _ => hzero q, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  rw [hform p hp]
  exact div_pos (mul_pos (hm.1 R ⟨p, hp⟩) hWpos) (mul_pos hn (hw p))

omit [DecidableEq V] in
/-- **Reach in the masked skeleton of a kept set is reach along its kept productions**: a rule
lies in the reach of `s` in `G.maskSub A` exactly when `s` reaches it in `G` through a chain of
productions of `A`. -/
theorem mem_reachSet_maskSub_iff_usedReaches {s R : V} {A : G.KeptSet} :
    R ∈ (G.maskSub A).reachSet s ↔ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R := by
  rw [mem_reachSet]
  constructor
  · intro h
    induction h with
    | refl => exact CountFlow.UsedReaches.refl
    | step _ q _ hm ih => exact ih.step q.1 q.2 hm
  · intro h
    induction h with
    | refl => exact CountFlow.UsedReaches.refl
    | step _ q hq hm ih => exact CountFlow.UsedReaches.step ih ⟨q, hq⟩ trivial hm

omit [DecidableEq V] in
/-- **A derivation of positive probability applies only kept productions**, from every rule the
start reaches through productions of a family `A`, when the rows are nonnegative and vanish off `A`
on those rules. -/
theorem Derivation.mem_of_prob_pos_of_maskReach {s : V} {A : ∀ R, Finset (G.Production R)}
    {P : G.ProdFun} (hP : ∀ T (q : G.Production T), 0 ≤ P T q)
    (hoff : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, p ∉ A R → P R p = 0)
    {R : V} (τ : G.Derivation R) (hR : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R)
    (hτ : 0 < τ.prob P) : ∀ q ∈ τ.uses, q.2 ∈ A q.1 := by
  induction τ with
  | @node R p ch ih =>
      rw [Derivation.prob_node] at hτ
      have hne := hτ.ne'
      rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hne
      have hpA : p ∈ A R := by
        by_contra hn
        exact hne.1 (hoff R hR p hn)
      intro q hq
      rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum] at hq
      rcases hq with rfl | ⟨c, _, hc⟩
      · exact hpA
      · have hcR : CountFlow.UsedReaches G (fun T q => q ∈ A T) s c.1 :=
          hR.step p hpA (Fin.pos c.2).ne'
        exact ih c.1 c.2 hcR (lt_of_le_of_ne (Derivation.prob_nonneg hP _)
          (hne.2 c (Finset.mem_univ c)).symm) q hc

omit [DecidableEq V] in
/-- **A derivation applying only productions of a family `A` has positive probability**, from
every rule the start reaches through productions of `A`, when the rows are positive on the
productions of `A` at those rules. -/
theorem Derivation.prob_pos_of_mem_of_maskReach {s : V} {A : ∀ R, Finset (G.Production R)}
    {P : G.ProdFun}
    (hpos : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, p ∈ A R → 0 < P R p)
    {R : V} (τ : G.Derivation R) (hR : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R)
    (hτ : ∀ q ∈ τ.uses, q.2 ∈ A q.1) : 0 < τ.prob P := by
  induction τ with
  | @node R p ch ih =>
      rw [Derivation.prob_node]
      have hpA : p ∈ A R :=
        hτ ⟨R, p⟩ (by rw [Derivation.uses_node]; exact Multiset.mem_cons_self _ _)
      refine mul_pos (hpos R hR p hpA) (Finset.prod_pos fun c _ => ?_)
      have hcR : CountFlow.UsedReaches G (fun T q => q ∈ A T) s c.1 :=
        hR.step p hpA (Fin.pos c.2).ne'
      refine ih c.1 c.2 hcR fun q hq => hτ q ?_
      rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum]
      exact Or.inr ⟨c, Finset.mem_univ c, hq⟩

/-! ### The powered sum at order zero -/

/-- **`Z^{(0)}(R) = 1` exactly when every derivation from `R` has positive `P`-probability**, at
strictly positive proper subcritical `Q`. -/
theorem twoLawPoweredSum_zero_eq_one_iff {P Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (R : V) :
    G.twoLawPoweredSum P Q 0 R = 1 ↔ ∀ τ : G.Derivation R, 0 < τ.prob P := by
  rw [twoLawPoweredSum_zero]
  constructor
  · intro h
    by_contra hn
    simp only [not_forall] at hn
    obtain ⟨τ₀, hτ₀⟩ := hn
    have hlt : (∑' τ : G.Derivation R,
        if 0 < τ.prob P then ENNReal.ofReal (τ.prob Q) else 0)
        < ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q) := by
      refine ENNReal.tsum_lt_tsum (i := τ₀) ?_ (fun τ => ?_) ?_
      · exact ne_top_of_le_ne_top
          (by rw [tsum_ofReal_prob_eq_one hQp hQs]; exact ENNReal.one_ne_top)
          (ENNReal.tsum_le_tsum fun τ => by split_ifs <;> simp)
      · split_ifs <;> simp
      · rw [if_neg hτ₀]
        exact ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hQ τ₀)
    rw [h, tsum_ofReal_prob_eq_one hQp hQs] at hlt
    exact lt_irrefl 1 hlt
  · intro h
    rw [tsum_congr fun τ => if_pos (h τ), tsum_ofReal_prob_eq_one hQp hQs]

/-! ### At the pricing of a mask -/

/-- **At the pricing of a mask, `Z^{(0)}(s) = 1` exactly when only kept productions are applied.**
On a skeleton, let `P` be proper rows equal to the pricing of a mask `A` (a kept set, at a positive
charge `γ` and mask shares `m`) on every rule the start `s` reaches through kept productions, and
`Q` priced rows. Then `Z^{(0)}(s) = 1` exactly when every derivation from `s` applies only kept
productions. -/
theorem twoLawPoweredSum_zero_eq_one_iff_of_maskPricing (s : V)
    {A : G.KeptSet} {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, (G.maskSub A).Production R → ℝ} (hm : G.IsMaskShare A m) {P : G.ProdFun}
    (hPp : G.IsProperLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) :
    G.twoLawPoweredSum P Q 0 s = 1 ↔ ∀ τ : G.Derivation s, ∀ q ∈ τ.uses, q.2 ∈ A q.1 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hoff : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, p ∉ A R → P R p = 0 :=
    fun R hR p hp => by
      rw [hPA R (mem_reachSet_maskSub_iff_usedReaches.2 hR) p]
      exact G.maskExtend_of_notMem A _ hp
  rw [twoLawPoweredSum_zero_eq_one_iff hQp hQs hQpos s]
  exact ⟨fun h τ => Derivation.mem_of_prob_pos_of_maskReach hPp.1 hoff τ .refl (h τ),
    fun h τ => Derivation.prob_pos_of_mem_of_maskReach
      (fun R hR p hp => maskLaw_pos_of_mem hγ hm hPp hPA
        (mem_reachSet_maskSub_iff_usedReaches.2 hR) hp) τ .refl (h τ)⟩

end Skeleton

end PricedGrammars
