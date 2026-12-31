/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.AutomatonCopy
import PricedGrammars.Countable.ComponentFinishing
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GrowGrammarLimit
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.ProductiveRestrictionDerivations
import PricedGrammars.Countable.SpineLaw
import PricedGrammars.Countable.WellFoundedClass

/-!
# The law of the grow grammars, read on the derivations of the skeleton

The grow grammar `G^{≤K}` (`CountableSkeleton.growGrammar`) is a grammar with its own pricing: at a
share profile `sp` of `G` it carries the KEEP shares and its least fixed point prices it. Its priced
law is a law on its own derivations, from the start copy `(s, 0)`. Forgetting the depth of every
copy sends such a derivation to a derivation of `G` from `s`; the image of the grow grammar's priced
law is the *grow law* on the derivations of `G`, the product over the nodes of `τ` of the grow
grammar's row at the node's depth. On a productive countable skeleton with a charge floor, at a
share profile, the grow law tends to the priced law `P_sp` in total variation and its expected
charge tends to the solved charge `x(s) = Γ̄_sp(s)` as the cap grows; with the limits of
`PricedGrammars/Countable/GrowGrammarLimit.lean` this is the limit of the grow grammars whole.

## Main definitions

* `CountableSkeleton.levelDerivMass` — the mass of a derivation at level-dependent rows.
* `CountableSkeleton.growRefEquiv` — the references of a copy of a production are those of the
  production.
* `CountableSkeleton.growForget` — forgetting the depth: from the grow grammar's derivations to
  `G`'s.
* `CountableSkeleton.growLevelRows`, `CountableSkeleton.growLaw` — the grow grammar's rows by level,
  and the grow law on the derivations of `G`.

## Main results

* `CountableSkeleton.tsum_fiber_growForget_eq_growLaw` — the grow grammar's priced law gives the
  derivations forgetting to `τ` total mass `growLaw γ sp K τ`; any charge, any shares.
* `CountableSkeleton.accumulatedCharge_growForget` — forgetting keeps the accumulated charge.
* `CountableSkeleton.growGrammar_productive`, `CountableSkeleton.isClassWF_growGrammar` — the grow
  grammar is productive and in class WF, for every skeleton.
* `CountableSkeleton.isFinishing_growGrammar`,
  `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_growGrammar` — under a charge floor, at a
  share profile, the grow grammar's priced law finishes and its expected charge is its least fixed
  point.
* `CountableSkeleton.tsum_growLaw`, `CountableSkeleton.tsum_growLaw_mul_accumulatedCharge` — under a
  charge floor, at a share profile, for a productive `s`, once the cap is at least the productive
  depth of `s`, the grow law has mass one and expected charge the grow value `z_K(s)`.
* `CountableSkeleton.tendsto_growLaw`, `CountableSkeleton.tendsto_tsum_growLaw_absDiff` — on a
  productive skeleton with a charge floor, at a share profile, the grow law tends to `P_sp` at every
  derivation and in total variation.
* `CountableSkeleton.tendsto_growLaw_expectedCharge` — under the same hypotheses its expected charge
  tends to `x(s)`.
* `CountableSkeleton.growGrammar_limit_law` — the limits together: the grow grammars' least fixed
  points, rows, law and expected charge tend to `x(s)`, `P_sp`'s rows, `P_sp` and `x(s)`; `x(s)` is
  `y(s) + 𝔥(s)`, `y` the expected charge of `P_sp` and `𝔥` the harmonic part; the exact depth
  limits' expected charge tends to `y(s)`.

## Modeling decisions

* **The law read on `G` is an image.** Nothing is formed on `G`'s rows: the grow law is the image of
  the grow grammar's priced law under forgetting (`tsum_fiber_growForget_eq_growLaw`), computed as a
  product of the grow grammar's rows along `τ`. It is defined at every cap; below the productive
  depth of `s` there is no start copy and no claim is made about it.
* **Level-dependent rows.** `levelDerivMass` reads a row function that depends on the depth of the
  node; at rows that do not depend on it, it is `derivMass` (`levelDerivMass_const`).
* **Total variation in `[0, ∞]`.** The absolute difference `|a − b|` is `(a − b) + (b − a)` with
  truncated subtraction, as in the library's height conditionals.

## Scope

Productivity and the charge floor are hypotheses of every limit of the grow grammars, as in
`PricedGrammars/Countable/GrowGrammarLimit.lean` (productivity is needed:
`CountableSkeleton.PhantomShareWitness.growValue_limit_ne_chargedLfp`; the limit without a floor is
not claimed). No rate of convergence is claimed, and forgetting is not claimed injective (the fibre
identity does not need it).

## Tags

countable skeleton, grow grammar, KEEP, forgetting, total variation, Scheffé, expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Masses at level-dependent rows -/

variable (G) in
/-- **The mass of a derivation at level-dependent rows** `r`, read from level `d`: the product,
over the nodes of the derivation, of the row `r_k(p|R)` of the level `k` of the node (the root at
`d`, its children at `d + 1`, …). At rows that do not depend on the level it is the mass of the
derivation (`CountableSkeleton.levelDerivMass_const`). -/
def levelDerivMass (r : ℕ → ∀ R, G.Production R → ℝ≥0∞) : ℕ → ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | d, _, .node p ch => r d _ p * ∏ S ∈ (G.mult _ p).support, ∏ i, levelDerivMass r (d + 1) (ch S i)

/-- Unfolding the level mass at a node, written over the references. -/
theorem levelDerivMass_node_eq_prod_ref (r : ℕ → ∀ R, G.Production R → ℝ≥0∞) (d : ℕ) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    G.levelDerivMass r d (.node p ch) =
      r d R p * ∏ x, G.levelDerivMass r (d + 1) (G.childrenEquiv p ch x) := by
  rw [levelDerivMass, Fintype.prod_sigma, ← Finset.prod_coe_sort]
  rfl

/-- At rows that do not depend on the level, the level mass is the mass of the derivation. -/
theorem levelDerivMass_const (Q : ∀ R, G.Production R → ℝ≥0∞) (d : ℕ) {R : V}
    (τ : G.Derivation R) : G.levelDerivMass (fun _ => Q) d τ = G.derivMass Q τ := by
  induction τ generalizing d with
  | node p ch ih =>
    rw [levelDerivMass, derivMass]
    exact congrArg _ (Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ih S i _)

/-- **Level masses converge to the mass** when the rows at every level converge to finite rows:
if `r_n(d)(p|R) → Q(p|R) ≠ ∞` at every level, rule and production, then the level mass of every
derivation from every level tends to its mass under `Q`. -/
theorem tendsto_levelDerivMass {r : ℕ → ℕ → ∀ R, G.Production R → ℝ≥0∞}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hQ : ∀ R p, Q R p ≠ ⊤)
    (hr : ∀ d R p, Tendsto (fun n => r n d R p) atTop (𝓝 (Q R p))) (d : ℕ) {R : V}
    (τ : G.Derivation R) :
    Tendsto (fun n => G.levelDerivMass (r n) d τ) atTop (𝓝 (G.derivMass Q τ)) := by
  have hfin : ∀ {R : V} (τ : G.Derivation R), G.derivMass Q τ ≠ ⊤ := by
    intro R τ
    induction τ with
    | node p ch ih =>
      rw [derivMass]
      exact ENNReal.mul_ne_top (hQ _ p) (ENNReal.prod_ne_top fun S _ =>
        ENNReal.prod_ne_top fun i _ => ih S i)
  induction τ generalizing d with
  | @node R p ch ih =>
    simp only [levelDerivMass]
    rw [derivMass]
    refine ENNReal.Tendsto.mul (hr d R p) (Or.inr ?_) ?_ (Or.inr (hQ R p))
    · exact ENNReal.prod_ne_top fun S _ => ENNReal.prod_ne_top fun i _ => hfin (ch S i)
    · exact ENNReal.tendsto_finsetProd_of_ne_top _
        (fun S _ => ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => ih S i (d + 1))
          fun i _ => hfin (ch S i))
        fun S _ => ENNReal.prod_ne_top fun i _ => hfin (ch S i)

/-! ### The references of a copy of the grow grammar -/

section References

variable {K : ℕ}

/-- A child of a kept production at the copy `(R, d)` has its copy at depth `d + 1`. -/
theorem growChild_mem (x : G.GrowRule K) (p : (G.growGrammar K).Production x) {S : V}
    (hS : G.mult x.1.1 p.1 S ≠ 0) : G.IsProductive S ∧ G.depth S + (x.1.2 + 1) ≤ K := by
  obtain ⟨hprod, hdep⟩ := p.2 S hS
  refine ⟨hprod, ?_⟩
  omega

/-- The grow grammar references the copy `(S, d + 1)` as often as `G` references `S`. -/
theorem growGrammar_mult_succ (x : G.GrowRule K) (p : (G.growGrammar K).Production x) {S : V}
    (h : G.IsProductive S ∧ G.depth S + (x.1.2 + 1) ≤ K) :
    (G.growGrammar K).mult x p ⟨(S, x.1.2 + 1), h⟩ = G.mult x.1.1 p.1 S := by
  rw [growGrammar_mult_apply, if_pos rfl]

/-- A copy the grow grammar references lies one level down. -/
theorem growGrammar_depth_of_mem_support (x : G.GrowRule K) (p : (G.growGrammar K).Production x)
    {y : G.GrowRule K} (hy : y ∈ ((G.growGrammar K).mult x p).support) : y.1.2 = x.1.2 + 1 := by
  by_contra h
  rw [Finsupp.mem_support_iff, growGrammar_mult_apply, if_neg h] at hy
  exact hy rfl

/-- The reference multiset of the grow grammar at a referenced copy is that of `G` at its rule. -/
theorem growGrammar_mult_of_mem_support (x : G.GrowRule K) (p : (G.growGrammar K).Production x)
    {y : G.GrowRule K} (hy : y ∈ ((G.growGrammar K).mult x p).support) :
    (G.growGrammar K).mult x p y = G.mult x.1.1 p.1 y.1.1 := by
  rw [growGrammar_mult_apply, if_pos (growGrammar_depth_of_mem_support x p hy)]

/-- The reference of the copy of a production answering a reference `(S, i)` of the production of
`G`: the `i`-th reference to the copy `(S, d + 1)`. -/
def growRef (x : G.GrowRule K) (p : (G.growGrammar K).Production x)
    (z : Σ S : (G.mult x.1.1 p.1).support, Fin (G.mult x.1.1 p.1 S)) :
    Σ y : ((G.growGrammar K).mult x p).support, Fin ((G.growGrammar K).mult x p y) :=
  ⟨⟨⟨(z.1.1, x.1.2 + 1), growChild_mem x p (Finsupp.mem_support_iff.mp z.1.2)⟩, by
      rw [Finsupp.mem_support_iff, growGrammar_mult_succ]
      exact Finsupp.mem_support_iff.mp z.1.2⟩,
    Fin.cast (growGrammar_mult_succ x p _).symm z.2⟩

/-- **The references of a copy of a production are the references of the production.** -/
def growRefEquiv (x : G.GrowRule K) (p : (G.growGrammar K).Production x) :
    (Σ S : (G.mult x.1.1 p.1).support, Fin (G.mult x.1.1 p.1 S)) ≃
      Σ y : ((G.growGrammar K).mult x p).support, Fin ((G.growGrammar K).mult x p y) where
  toFun := growRef x p
  invFun y := ⟨⟨y.1.1.1.1, by
      rw [Finsupp.mem_support_iff, ← growGrammar_mult_of_mem_support x p y.1.2]
      exact Finsupp.mem_support_iff.mp y.1.2⟩,
    Fin.cast (growGrammar_mult_of_mem_support x p y.1.2) y.2⟩
  left_inv _ := rfl
  right_inv y := by
    obtain ⟨⟨⟨⟨S, k⟩, hk⟩, hy⟩, j⟩ := y
    have := growGrammar_depth_of_mem_support x p hy
    simp only at this
    subst this
    rfl

end References

/-! ### Forgetting the depth -/

/-- **Forgetting the depth**: a derivation of the grow grammar from the copy `(R, d)` goes to the
derivation of `G` from `R` applying, at every node, the production its copy copies. -/
def growForget {K : ℕ} : ∀ {x : G.GrowRule K}, (G.growGrammar K).Derivation x → G.Derivation x.1.1
  | x, .node p ch => .node p.1 ((G.childrenEquiv p.1).symm fun z =>
      growForget (ch (growRef x p z).1.1 (growRef x p z).2))

/-- Forgetting at a node, written over the references. -/
theorem growForget_node {K : ℕ} (x : G.GrowRule K) (p : (G.growGrammar K).Production x)
    (c : ∀ y : Σ y : ((G.growGrammar K).mult x p).support, Fin ((G.growGrammar K).mult x p y),
      (G.growGrammar K).Derivation y.1.1) :
    growForget (Derivation.node (G := G.growGrammar K) p
        (((G.growGrammar K).childrenEquiv p).symm c)) =
      Derivation.node p.1
        ((G.childrenEquiv p.1).symm fun z => growForget (c (growRef x p z))) := by
  rw [growForget]
  congr 2
  funext z
  congr 1
  exact dif_pos (growRef x p z).1.2

open Classical in
/-- **The fibre of forgetting carries the level mass**: under a row function `Q` on the grow
grammar that reads, at the copy `(R, d)`, the level-`d` row `r_d` of `G` (zero at the productions
not kept `K − d` levels above the cap), the derivations from the copy `(R, d)` that forget to `τ`
have total mass the level mass of `τ` from level `d`. -/
theorem tsum_fiber_growForget {K : ℕ} (Q : ∀ x, (G.growGrammar K).Production x → ℝ≥0∞)
    (r : ℕ → ∀ R, G.Production R → ℝ≥0∞) (hQ : ∀ x p, Q x p = r x.1.2 x.1.1 p.1)
    (h0 : ∀ d R (p : G.Production R), ¬ G.IsGrowKept (K - d) p → r d R p = 0) {R : V}
    (τ : G.Derivation R) (d : ℕ) (h : G.IsProductive R ∧ G.depth R + d ≤ K) :
    ∑' σ : (G.growGrammar K).Derivation ⟨(R, d), h⟩,
        (if growForget σ = τ then (G.growGrammar K).derivMass Q σ else 0) =
      G.levelDerivMass r d τ := by
  induction τ generalizing d with
  | @node R p ch ih =>
  set x : G.GrowRule K := ⟨(R, d), h⟩
  rw [tsum_derivation_eq (G := G.growGrammar K) x, levelDerivMass_node_eq_prod_ref]
  by_cases hk : G.IsGrowKept (K - d) p
  · rw [tsum_eq_single (⟨p, hk⟩ : (G.growGrammar K).Production x)]
    · set p' : (G.growGrammar K).Production x := ⟨p, hk⟩
      set σ := growRefEquiv x p'
      have hterm : ∀ c' : (∀ y : Σ y : ((G.growGrammar K).mult x p').support,
            Fin ((G.growGrammar K).mult x p' y), (G.growGrammar K).Derivation y.1.1),
          (if growForget (Derivation.node (G := G.growGrammar K) p'
              (((G.growGrammar K).childrenEquiv p').symm c')) = Derivation.node p ch then
            (G.growGrammar K).derivMass Q (Derivation.node (G := G.growGrammar K) p'
              (((G.growGrammar K).childrenEquiv p').symm c'))
            else 0) =
          r d R p * ∏ z, (if growForget (c' (growRef x p' z)) = G.childrenEquiv p ch z
            then (G.growGrammar K).derivMass Q (c' (growRef x p' z)) else 0) := by
        intro c'
        have h3 : (Derivation.node p ((G.childrenEquiv p).symm fun z =>
            growForget (c' (growRef x p' z))) = Derivation.node p ch) ↔
            ∀ z, growForget (c' (growRef x p' z)) = G.childrenEquiv p ch z := by
          rw [Derivation.node.injEq, heq_eq_eq]
          exact ⟨fun hc z => congrFun ((Equiv.symm_apply_eq _).mp hc.2) z,
            fun hz => ⟨rfl, (Equiv.symm_apply_eq _).mpr (funext hz)⟩⟩
        rw [growForget_node x p' c', derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, h3,
          ← Equiv.prod_comp σ, Finset.prod_ite_zero, hQ]
        simp only [Finset.mem_univ, true_implies]
        split_ifs
        · rfl
        · rw [mul_zero]
      rw [tsum_congr hterm, ENNReal.tsum_mul_left]
      congr 1
      set D : (Σ y : ((G.growGrammar K).mult x p').support,
          Fin ((G.growGrammar K).mult x p' y)) → Type _ :=
        fun y => (G.growGrammar K).Derivation y.1.1
      rw [← (Equiv.piCongrLeft D σ).tsum_eq]
      have hpi : ∀ (c'' : ∀ z, D (σ z)) z,
          Equiv.piCongrLeft D σ c'' (growRef x p' z) = c'' z :=
        fun c'' z => Equiv.piCongrLeft_apply_apply D σ c'' z
      simp only [hpi]
      exact (ENNReal.tsum_pi_prod (fun z (e : D (σ z)) =>
        if growForget e = G.childrenEquiv p ch z then (G.growGrammar K).derivMass Q e
          else 0)).trans
        (Finset.prod_congr rfl fun z _ => ih z.1.1 z.2 (d + 1) (σ z).1.1.2)
    · intro p'' hp''
      refine ENNReal.tsum_eq_zero.mpr fun c' => if_neg ?_
      intro he
      exact hp'' (Subtype.ext (Derivation.node.inj ((growForget_node x p'' c').symm.trans he)).1)
  · rw [h0 d R p hk, zero_mul]
    refine ENNReal.tsum_eq_zero.mpr fun p' => ENNReal.tsum_eq_zero.mpr fun c' => if_neg ?_
    intro he
    have := (Derivation.node.inj ((growForget_node x p' c').symm.trans he)).1
    exact hk (this ▸ p'.2)

/-- **Forgetting keeps the accumulated charge**: a derivation of the grow grammar at the copied
charge and the derivation of `G` it forgets to carry the same accumulated charge. -/
theorem accumulatedCharge_growForget {K : ℕ} (γ : ∀ R, G.Production R → ℝ≥0) {x : G.GrowRule K}
    (σ : (G.growGrammar K).Derivation x) :
    (growForget σ).accumulatedCharge γ = σ.accumulatedCharge (G.growCharge K γ) := by
  induction σ with
  | @node x p ch ih =>
    set c := (G.growGrammar K).childrenEquiv p ch
    have hch : ch = ((G.growGrammar K).childrenEquiv p).symm c := (Equiv.symm_apply_apply _ _).symm
    rw [hch, growForget_node, Derivation.accumulatedCharge_node_eq_sum_ref,
      Derivation.accumulatedCharge_node_eq_sum_ref, Equiv.apply_symm_apply,
      ← Equiv.sum_comp (growRefEquiv x p)]
    refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    have h1 := congrFun ((G.childrenEquiv p.1).apply_symm_apply
      fun z => growForget (c (growRef x p z))) z
    exact (congrArg (Derivation.accumulatedCharge γ) h1).trans
      (ih (growRef x p z).1.1 (growRef x p z).2)

/-! ### The grow grammar is a well-founded, productive, floored grammar -/

section GrowFacts

variable {K : ℕ}

/-- **The grow grammar is productive**: every kept copy has a derivation (its witness production
is kept). -/
theorem growGrammar_productive (K : ℕ) : (G.growGrammar K).Productive := by
  suffices h : ∀ n, ∀ x : G.GrowRule K, G.depth x.1.1 = n → (G.growGrammar K).IsProductive x from
    fun x => h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx
  have hd := x.2.2
  refine .step ⟨G.witnessProduction x.2.1, isGrowKept_witnessProduction x.2.1 (by omega)⟩
    fun y hy => ?_
  have hy' := growGrammar_depth_of_mem_support x _ (Finsupp.mem_support_iff.mpr hy)
  rw [growGrammar_mult_of_mem_support x _ (Finsupp.mem_support_iff.mpr hy)] at hy
  exact ih _ (hx ▸ (G.witnessProduction_spec x.2.1 hy).2) y rfl

/-- **The grow grammar is in class WF**: the levels left to the cap strictly decrease along every
reference. -/
theorem isClassWF_growGrammar (K : ℕ) : (G.growGrammar K).IsClassWF :=
  isClassWF_of_rank (fun x : G.GrowRule K => K - x.1.2) fun x y ⟨p, hp⟩ => by
    have h1 := growGrammar_depth_of_mem_support x p (Finsupp.mem_support_iff.mpr hp)
    have h2 := x.depth_lt
    omega

/-- **The KEEP shares of the grow grammar form a share profile** at a share profile of `G`. -/
theorem isShareProfile_growShares {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (K : ℕ) : (G.growGrammar K).IsShareProfile (G.growShares K sp) := by
  have hM : ∀ x : G.GrowRule K, ∀ p : (G.growGrammar K).Production x,
      sp x.1.1 p.1 ≤ ∑' q : (G.growGrammar K).Production x, sp x.1.1 q.1 ∧
        ∑' q : (G.growGrammar K).Production x, sp x.1.1 q.1 ≤ 1 := fun x p =>
    ⟨ENNReal.le_tsum (f := fun q : (G.growGrammar K).Production x => sp x.1.1 q.1) p,
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (hsp.2 x.1.1).le⟩
  refine ⟨fun x p => ⟨?_, ?_⟩, fun x => ?_⟩
  · exact ENNReal.div_pos (hsp.1 _ _).1.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (hM x p).2)
  · exact ENNReal.div_ne_top (hsp.1 _ _).2 ((hsp.1 _ _).1.trans_le (hM x p).1).ne'
  · obtain ⟨p⟩ := (G.growGrammar K).nonempty x
    simp only [shareScale_apply, growShares, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel ((hsp.1 _ _).1.trans_le (hM x p).1).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hM x p).2)

/-- The copied charge keeps a charge floor. -/
theorem HasChargeFloor.growCharge {γ : ∀ R, G.Production R → ℝ≥0} (hF : G.HasChargeFloor γ)
    (K : ℕ) : (G.growGrammar K).HasChargeFloor (G.growCharge K γ) := by
  obtain ⟨c, hc, hcγ⟩ := hF
  exact ⟨c, hc, fun x p => hcγ _ _⟩

/-- **The least fixed point of the grow grammar is a solved charge** under a charge floor, at a
share profile. -/
theorem isSolvedCharge_growGrammar {γ : ∀ R, G.Production R → ℝ≥0} (hF : G.HasChargeFloor γ)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) (K : ℕ) :
    (G.growGrammar K).IsSolvedCharge (G.growCharge K γ) (G.growShares K sp)
      ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp)) :=
  isSolvedCharge_chargedLfp (growGrammar_productive K) (isShareProfile_growShares hsp K).1
    ((hF.growCharge K).hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile
      (isShareProfile_growShares hsp K))

/-- **The grow grammar's priced law finishes** under a charge floor, at a share profile. -/
theorem isFinishing_growGrammar {γ : ∀ R, G.Production R → ℝ≥0} (hF : G.HasChargeFloor γ)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) (K : ℕ) :
    (G.growGrammar K).IsFinishing ((G.growGrammar K).pricingOutput (G.growCharge K γ)
      (G.growShares K sp)
      ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp))) :=
  (isSolvedCharge_growGrammar hF hsp K).isFinishing_pricingOutput_of_isClassWF
    (isClassWF_growGrammar K) (growGrammar_productive K) (isShareProfile_growShares hsp K).1
    fun x => ((isShareProfile_growShares hsp K).2 x).le

/-- **The grow grammar's priced law has expected charge its least fixed point** (an exact
profile, class WF) under a charge floor, at a share profile. -/
theorem tsum_derivMass_mul_accumulatedCharge_growGrammar {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (x : G.GrowRule K) :
    ∑' σ : (G.growGrammar K).Derivation x, (G.growGrammar K).derivMass
        ((G.growGrammar K).pricingOutput (G.growCharge K γ) (G.growShares K sp)
          ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp))) σ *
        σ.accumulatedCharge (G.growCharge K γ) =
      G.growValue γ sp (K - x.1.2) x.1.1 := by
  have hx := isSolvedCharge_growGrammar hF hsp K
  have hexact := hx.isExactAt_of_isClassWF (isClassWF_growGrammar K)
    (hF.growCharge K).hasPerRuleChargeFloor.isPositiveCharge
    fun x => ((isShareProfile_growShares hsp K).2 x).le
  have h := tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_eq
    (isShareProfile_growShares hsp K).2 hx (congrFun (isFinishing_growGrammar hF hsp K) x)
  rw [hexact, Pi.zero_apply, add_zero, chargedLfp_growGrammar] at h
  exact h

end GrowFacts

/-! ### The grow law on the derivations of `G` -/

variable (G) in
/-- **The level rows of the grow grammar** at the cap `K`: at level `d` the row the grow grammar's
priced law gives the copies `(R, d)`, `sp'_{K−d}(p)·z_{K−d}(R)/γ_{z_{K−d−1}}(p)` with `sp'` the
rescaled kept shares and `z` the grow values (`CountableSkeleton.growGrammar_pricingOutput`); zero
at the productions not kept. At levels `d ≥ K` there is no copy and the rows are zero. -/
def growLevelRows (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞) (K : ℕ) :
    ℕ → ∀ R, G.Production R → ℝ≥0∞ :=
  fun d R p => G.growKeptShares sp (K - d) R p * G.growValue γ sp (K - d) R /
    G.prodCharge γ (G.growValue γ sp (K - d - 1)) p

variable (G) in
/-- **The grow law on the derivations of `G`**: the mass the grow grammar `G^{≤K}`'s priced law
gives, from the start copy `(s, 0)`, to the derivations that forget to `τ`
(`CountableSkeleton.tsum_fiber_growForget_eq_growLaw`): the product over the nodes of `τ` of the
grow grammar's row at the node's depth. The product is defined at every cap; its reading as a mass
from `(s, 0)` needs `s` productive of productive depth at most `K`. -/
def growLaw (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞) (K : ℕ) {R : V}
    (τ : G.Derivation R) : ℝ≥0∞ :=
  G.levelDerivMass (G.growLevelRows γ sp K) 0 τ

/-- The grow grammar's priced law reads the level rows. -/
theorem pricingOutput_growGrammar_eq_growLevelRows (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) {K : ℕ} (x : G.GrowRule K)
    (p : (G.growGrammar K).Production x) :
    (G.growGrammar K).pricingOutput (G.growCharge K γ) (G.growShares K sp)
        ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp)) x p =
      G.growLevelRows γ sp K x.1.2 x.1.1 p.1 := by
  have hm : K - x.1.2 = (K - x.1.2 - 1) + 1 := by have := x.depth_lt; omega
  rw [growGrammar_pricingOutput γ sp x hm, growLevelRows, ← hm]

/-- The level rows vanish at the productions not kept. -/
theorem growLevelRows_of_not_isGrowKept (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) {K d : ℕ} {R : V} {p : G.Production R}
    (hp : ¬ G.IsGrowKept (K - d) p) : G.growLevelRows γ sp K d R p = 0 := by
  rw [growLevelRows, growKeptShares, keptShares_apply,
    Set.indicator_of_notMem (show p ∉ {p | G.IsGrowKept (K - d) p} from hp), ENNReal.zero_div,
    zero_mul, ENNReal.zero_div]

open Classical in
/-- **The grow law is the grow grammar's priced law read on `G`**: the derivations of the grow
grammar from the start copy `(s, 0)` that forget to `τ` carry, under its priced law, total mass
`growLaw γ sp K τ`; any charge, any shares. -/
theorem tsum_fiber_growForget_eq_growLaw (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) {K : ℕ} {s : V} (h : G.IsProductive s ∧ G.depth s + 0 ≤ K)
    (τ : G.Derivation s) :
    ∑' σ : (G.growGrammar K).Derivation ⟨(s, 0), h⟩,
        (if growForget σ = τ then (G.growGrammar K).derivMass
          ((G.growGrammar K).pricingOutput (G.growCharge K γ) (G.growShares K sp)
            ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp))) σ
          else 0) =
      G.growLaw γ sp K τ :=
  tsum_fiber_growForget _ _ (pricingOutput_growGrammar_eq_growLevelRows γ sp)
    (fun _ _ _ hp => growLevelRows_of_not_isGrowKept γ sp hp) τ 0 h

open Classical in
/-- Reading a function of the derivations of `G` under the grow law is reading it, through
forgetting, under the grow grammar's priced law. Here `s` is productive, of productive depth at most
`K`. -/
theorem tsum_growLaw_mul (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞)
    {K : ℕ} {s : V} (h : G.IsProductive s ∧ G.depth s + 0 ≤ K) (f : G.Derivation s → ℝ≥0∞) :
    ∑' τ : G.Derivation s, G.growLaw γ sp K τ * f τ =
      ∑' σ : (G.growGrammar K).Derivation ⟨(s, 0), h⟩, (G.growGrammar K).derivMass
          ((G.growGrammar K).pricingOutput (G.growCharge K γ) (G.growShares K sp)
            ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp))) σ *
        f (growForget σ) := by
  simp only [← tsum_fiber_growForget_eq_growLaw γ sp h, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun σ => ?_
  rw [tsum_eq_single (growForget σ) fun τ hτ => by rw [if_neg (Ne.symm hτ), zero_mul],
    if_pos rfl]

/-! ### The limits of the grow law -/

section Limits

variable {γ : ∀ R, G.Production R → ℝ≥0} {sp : ∀ R, G.Production R → ℝ≥0∞}

/-- **The grow law is a law on the derivations from `s`** for a productive `s`, once the cap is at
least the productive depth of `s`: under a charge floor, at a share profile, its total mass is one.
-/
theorem tsum_growLaw (hF : G.HasChargeFloor γ) (hsp : G.IsShareProfile sp) {K : ℕ} {s : V}
    (hs : G.IsProductive s) (hK : G.depth s ≤ K) :
    ∑' τ : G.Derivation s, G.growLaw γ sp K τ = 1 := by
  have h := tsum_growLaw_mul γ sp (s := s) ⟨hs, by omega⟩ fun _ => 1
  simp only [mul_one] at h
  rw [h, tsum_derivMass]
  exact congrFun (isFinishing_growGrammar hF hsp K) _

/-- **The expected charge of the grow law is the least fixed point of the grow grammar**: for a
productive `s`, once the cap `K` is at least the productive depth of `s`, under a charge floor, at a
share profile, the grow law's expected charge read on `G` is the grow value `z_K(s)`. -/
theorem tsum_growLaw_mul_accumulatedCharge (hF : G.HasChargeFloor γ) (hsp : G.IsShareProfile sp)
    {K : ℕ} {s : V} (hs : G.IsProductive s) (hK : G.depth s ≤ K) :
    ∑' τ : G.Derivation s, G.growLaw γ sp K τ * τ.accumulatedCharge γ = G.growValue γ sp K s := by
  rw [tsum_growLaw_mul γ sp (s := s) ⟨hs, by omega⟩]
  simp only [accumulatedCharge_growForget]
  exact tsum_derivMass_mul_accumulatedCharge_growGrammar hF hsp _

/-- The level rows of the grow grammars tend to the priced law's rows as the cap grows, at every
level. Here `G` is productive, `γ` has a charge floor and `sp` is a share profile. -/
theorem tendsto_growLevelRows (hG : G.Productive) (hF : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (d : ℕ) (R : V) (p : G.Production R) :
    Tendsto (fun K => G.growLevelRows γ sp K d R p) atTop
      (𝓝 (G.pricingOutput γ sp (G.chargedLfp γ sp) R p)) := by
  refine ((tendsto_growRow hG hF hsp R p).comp (tendsto_sub_atTop_nat (d + 1))).congr'
    (eventually_atTop.mpr ⟨d + 1, fun K hK => ?_⟩)
  have h2 : K - (d + 1) = K - d - 1 := by omega
  have h1 : K - d - 1 + 1 = K - d := by omega
  simp only [Function.comp_apply, growLevelRows, h2, h1]

/-- **The grow law tends to the priced law at every derivation**: on a productive skeleton with a
charge floor, at a share profile, `growLaw γ sp K τ → P_sp(τ)` as the cap grows. -/
theorem tendsto_growLaw (hG : G.Productive) (hF : G.HasChargeFloor γ) (hsp : G.IsShareProfile sp)
    {R : V} (τ : G.Derivation R) :
    Tendsto (fun K => G.growLaw γ sp K τ) atTop
      (𝓝 (G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ)) := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hF
  refine tendsto_levelDerivMass (fun R p => ?_) (tendsto_growLevelRows hG hF hsp) 0 τ
  rw [← hx.pricedLaw_rows]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top ((hx.pricedLaw.productionLaw R).coe_le_one p)

/-- **The law of the grow grammars tends to the priced law in total variation**: on a productive
skeleton with a charge floor, at a share profile, `Σ_τ |growLaw_K(τ) − P_sp(τ)| → 0` over the
derivations from `s` as the cap grows (the absolute difference written `(a − b) + (b − a)` in
`[0, ∞]`). -/
theorem tendsto_tsum_growLaw_absDiff (hG : G.Productive) (hF : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (s : V) :
    Tendsto (fun K => ∑' τ : G.Derivation s,
        ((G.growLaw γ sp K τ - G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ) +
          (G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ -
            G.growLaw γ sp K τ))) atTop (𝓝 0) := by
  have hfin := (safe_pricing_finishing_of_hasChargeFloor hG hsp hF).2.2.2.2
  have hP : ∑' τ : G.Derivation s,
      G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ = 1 := by
    rw [tsum_derivMass]
    exact congrFun hfin s
  refine ENNReal.tendsto_tsum_tsub_add_tsub_of_tendsto (by rw [hP]; exact ENNReal.one_ne_top)
    (eventually_atTop.mpr ⟨G.depth s, fun K hK => ?_⟩) fun τ => tendsto_growLaw hG hF hsp τ
  rw [hP, tsum_growLaw hF hsp (hG s) hK]

/-- **The expected charge of the grow law tends to the solved charge**: on a productive skeleton
with a charge floor, at a share profile, the expected charge of the grow grammar's law read on
`G` tends to `x(s) = Γ̄_sp(s)` as the cap grows. -/
theorem tendsto_growLaw_expectedCharge (hG : G.Productive) (hF : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (s : V) :
    Tendsto (fun K => ∑' τ : G.Derivation s, G.growLaw γ sp K τ * τ.accumulatedCharge γ) atTop
      (𝓝 (G.chargedLfp γ sp s)) :=
  (tendsto_growValue hG hF hsp s).congr' (eventually_atTop.mpr ⟨G.depth s, fun _ hK =>
    (tsum_growLaw_mul_accumulatedCharge hF hsp (hG s) hK).symm⟩)

/-- **The limit of the grow grammars is the solved charge**. On a productive countable skeleton with
a charge floor, at a share profile `sp`, with `x = Γ̄_sp`, `P_sp` its priced law, `y = Γ̄^γ_{P_sp}`
and `𝔥` the harmonic part: the least fixed point of the grow grammar under KEEP at `(s, 0)` tends to
`x(s)`; its rows tend to `P_sp`'s; its law, read on the derivations of `G` from `s`, tends to `P_sp`
in total variation; its expected charge tends to `x(s)`, which is `y(s) + 𝔥(s)`; and the expected
charge of `P_sp` conditioned on height at most `K` (the exact depth limit) tends to `y(s)`. Without
a productive skeleton `x = y + 𝔥` can fail
(`CountableSkeleton.ProductiveSkeletonNeededWitness.phantomSkeleton_isExactProfile_ne`: exact, so
`𝔥 = 0`, with `y = 1` and `x = 2` at a rule); what holds at every rule at a share profile is
`CountableSkeleton.chargedLfp_eq_expectedCharge_potential_harmonicPart_of_isShareProfile`. -/
theorem growGrammar_limit_law (hG : G.Productive) (hF : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (s : V) :
    Tendsto (fun K => (G.growGrammar (G.depth s + K)).chargedLfp
      (G.growCharge (G.depth s + K) γ) (G.growShares (G.depth s + K) sp)
        ⟨(s, 0), hG s, by simp⟩) atTop (𝓝 (G.chargedLfp γ sp s)) ∧
    (∀ (R : V) (p : G.Production R),
      Tendsto (fun n => G.growKeptShares sp (n + 1) R p * G.growValue γ sp (n + 1) R /
        G.prodCharge γ (G.growValue γ sp n) p) atTop
        (𝓝 (G.pricingOutput γ sp (G.chargedLfp γ sp) R p))) ∧
    Tendsto (fun K => ∑' τ : G.Derivation s,
        ((G.growLaw γ sp K τ - G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ) +
          (G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ -
            G.growLaw γ sp K τ))) atTop (𝓝 0) ∧
    Tendsto (fun K => ∑' τ : G.Derivation s, G.growLaw γ sp K τ * τ.accumulatedCharge γ) atTop
      (𝓝 (G.chargedLfp γ sp s)) ∧
    G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) s +
        G.harmonicPart γ sp (G.chargedLfp γ sp) s = G.chargedLfp γ sp s ∧
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ
          else 0) / G.heightMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) K s *
          τ.accumulatedCharge γ) atTop
      (𝓝 (G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) s)) :=
  ⟨tendsto_chargedLfp_growGrammar hG hF hsp s, tendsto_growRow hG hF hsp,
    tendsto_tsum_growLaw_absDiff hG hF hsp s, tendsto_growLaw_expectedCharge hG hF hsp s,
    congrFun ((isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp
      hF).expectedCharge_add_harmonicPart hsp.2) s,
    tendsto_heightConditioned_expectedCharge_of_isShareProfile hF hsp s⟩

end Limits

end CountableSkeleton

end PricedGrammars

end
