/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.StructureChange.UnionComposeAdmissibility

/-!
# Pricing the union of grammars

The union of admissible grammars `G i` (starts `s i`) under a fresh start rule, charged by the
components' charges and positive start charges `γ°_i` on the fresh start productions, is an
admissible grammar; at all shares of the components and all start shares, each component keeps
its from-zero solves and its chart exactly, since the union reads a component only
through a reference-closed copy of it. Only the fresh start is solved anew: its production `i`
has solved charge `Γ̄^⊔_i = γ°_i + Γ̄_i(s_i)` through it, the chart of the start row is
`m^⊔_i·Γ̄(s_⊔)/(k·Γ̄^⊔_i)` (`k` the number of components), and at share vectors it is the normalised
vector `m^⊔_i/Γ̄^⊔_i / Σ_j m^⊔_j/Γ̄^⊔_j`. For mixture weights `ν` in the open simplex exactly one
start share vector prices the start row at `ν`, the closed form `startShares`.

## Main results

* `Skeleton.unionGraph_isAdmissibleGrammar` — the union of admissible grammars is admissible at the
  fresh start, at positive start charges.
* `Skeleton.unionGraph_chargedLfp_some`, `Skeleton.unionGraph_chart_some` —
  every component keeps its from-zero solve and its chart, at every charge and shares.
* `Skeleton.unionGraph_keeps_pricing` — the two together with admissibility.
* `Skeleton.unionGraph_chart_none_eq` — the chart of the start row, at every charge and
  shares.
* `Skeleton.unionGraph_chargedLfp_none`, `Skeleton.unionGraph_chart_none_normalized` — for
  productive components and positive charges and shares, those of the fresh start among them, the
  from-zero solve at the fresh start and the start row in normalised form.
* `Skeleton.startShares_componentStartChargedLfp_pos`,
  `Skeleton.sum_startShares_componentStartChargedLfp`, `Skeleton.unionGraph_chart_none_startShares`,
  `Skeleton.existsUnique_startShares_unionGraph_chart_none` — at share vectors of admissible
  components and positive start charges, the start shares realising given mixture weights: positive,
  summing to the number of components, realising the weights, and the only start share vector that
  does.

## Modeling decisions

* **Pricing coordinates only.** The union is priced by its own from-zero solve at the charge
  `unionProdFun γ γ°` and the shares `unionProdFun m m^⊔`; the start row is an output of that
  pricing.
* **Start share vectors** are positive start shares summing to the number of components (the
  out-degree of the fresh start), the normalisation of a share vector at that rule.

## Scope

The union is stated for a nonempty finite index type whenever admissibility or the start row is
read. The law of the union is treated elsewhere.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)

/-! ### Admissibility -/

/-- A production function on the union built from positive production functions of the
components and positive start values is positive. -/
theorem unionProdFun_pos [Nonempty ι] {f : ∀ i, (G i).ProdFun} {f₀ : ι → ℝ}
    (hf : ∀ i, (G i).IsPositiveCharge (f i)) (hf₀ : ∀ i, 0 < f₀ i) :
    (unionGraph G s).IsPositiveCharge (unionProdFun G s f f₀) := by
  intro x p
  rcases x with _ | ⟨i, R⟩
  · exact hf₀ p
  · exact hf i R p

/-- **The union of admissible grammars is admissible** at the fresh start, at positive start
charges. -/
theorem unionGraph_isAdmissibleGrammar [Nonempty ι] {γ : ∀ i, (G i).ProdFun}
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i)) {γ₀ : ι → ℝ} (hγ₀ : ∀ i, 0 < γ₀ i) :
    (unionGraph G s).IsAdmissibleGrammar none (unionProdFun G s γ γ₀) :=
  ⟨unionGraph_isPreconditioned G s fun i => (hadm i).preconditioned,
    unionGraph_productive G s fun i => (hadm i).productive,
    (unionProdFun_pos G s (fun i => (hadm i).charge_pos) hγ₀).isActiveCharge none⟩

/-! ### Every component keeps its pricing -/

/-- **A component keeps its from-zero solve** in the union, at every charge, shares, start charges
and start shares. -/
theorem unionGraph_chargedLfp_some [Nonempty ι] (γ m : ∀ i, (G i).ProdFun)
    (γ₀ m₀ : ι → ℝ) (i : ι) (R : V i) :
    (unionGraph G s).chargedLfp (unionProdFun G s γ γ₀) (unionProdFun G s m m₀)
        (some ⟨i, R⟩) = (G i).chargedLfp (γ i) (m i) R :=
  (chargedLfp_comap (H := G i) (G := unionGraph G s)
    (f := fun R : V i => (some ⟨i, R⟩ : Option (Σ j, V j))) (e := fun _ => Equiv.refl _)
    (unionEmbedding_injective i) (fun R p S => sigmaGraph_mult_self G i R p S)
    (fun R p T h => exists_of_unionGraph_mult_ne_zero G s i R p T h)
    (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) R).symm

/-- **A component keeps its chart** in the union, at every charge, shares, start charges and
start shares. -/
theorem unionGraph_chart_some [Nonempty ι] (γ m : ∀ i, (G i).ProdFun) (γ₀ m₀ : ι → ℝ)
    (i : ι) (R : V i) (p : (G i).Production R) :
    (unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) (some ⟨i, R⟩) p =
      (G i).chart (γ i) (m i) R p :=
  (chart_comap (H := G i) (G := unionGraph G s)
    (f := fun R : V i => (some ⟨i, R⟩ : Option (Σ j, V j))) (e := fun _ => Equiv.refl _)
    (unionEmbedding_injective i) (fun R p S => sigmaGraph_mult_self G i R p S)
    (fun R p T h => exists_of_unionGraph_mult_ne_zero G s i R p T h)
    (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) R p).symm

/-- **The union is admissible and keeps every component's pricing**: at positive start charges the
union of admissible grammars is admissible at the fresh start, and at all shares of the components
and all start shares each component keeps its from-zero solve and its chart. -/
theorem unionGraph_keeps_pricing [Nonempty ι] (γ : ∀ i, (G i).ProdFun)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i)) (γ₀ : ι → ℝ) (hγ₀ : ∀ i : ι, 0 < γ₀ i) :
    (unionGraph G s).IsAdmissibleGrammar none (unionProdFun G s γ γ₀) ∧
    ∀ (m : ∀ i, (G i).ProdFun) (m₀ : ι → ℝ) (i : ι) (R : V i),
      (unionGraph G s).chargedLfp (unionProdFun G s γ γ₀) (unionProdFun G s m m₀)
          (some ⟨i, R⟩) =
        (G i).chargedLfp (γ i) (m i) R ∧
      ∀ p : (G i).Production R,
        (unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) (some ⟨i, R⟩) p =
          (G i).chart (γ i) (m i) R p :=
  ⟨unionGraph_isAdmissibleGrammar G s hadm hγ₀, fun m m₀ i R =>
    ⟨unionGraph_chargedLfp_some G s γ m γ₀ m₀ i R,
        unionGraph_chart_some G s γ m γ₀ m₀ i R⟩⟩

/-! ### The start row -/

/-- The production charge of the start production `i` reads the start of `G i` only. -/
theorem unionGraph_prodCharge_none [Nonempty ι] (γ : (unionGraph G s).ProdFun)
    (x : Option (Σ j, V j) → ℝ) (i : ι) :
    (unionGraph G s).prodCharge γ x (R := none) i = γ none i + x (some ⟨i, s i⟩) := by
  have hmn : ∀ T, (unionGraph G s).mult none i T = if T = some ⟨i, s i⟩ then 1 else 0 :=
    addStart_mult_none (sigmaGraph G) (unionTarget s) i
  simp only [prodCharge, hmn, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The chart of the start row** of the union, at every charge and shares of the components, start
charges `γ°` and start shares `m^⊔`: the start production `i` has the chart
`m^⊔_i·Γ̄(s_⊔)/(k·(γ°_i + Γ̄_i(s_i)))`, with `k` the number of components, `Γ̄(s_⊔)` the from-zero
solve of the union at its fresh start and `Γ̄_i(s_i)` that of the component `i` at its start. -/
theorem unionGraph_chart_none_eq [Nonempty ι] (γ m : ∀ i, (G i).ProdFun)
    (γ₀ m₀ : ι → ℝ) (i : ι) :
    (unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) none i =
      m₀ i * (unionGraph G s).chargedLfp (unionProdFun G s γ γ₀) (unionProdFun G s
          m m₀) none /
        (Fintype.card ι * (γ₀ i + (G i).chargedLfp (γ i) (m i) (s i))) := by
  have hc := unionGraph_prodCharge_none G s (unionProdFun G s γ γ₀)
    ((unionGraph G s).chargedLfp (unionProdFun G s γ γ₀) (unionProdFun G s m m₀)) i
  have hW := unionGraph_chargedLfp_some G s γ m γ₀ m₀ i (s i)
  change unionProdFun G s m m₀ none i * _ /
      (((unionGraph G s).n none : ℝ) * (unionGraph G s).prodCharge _ _ (R := none) i) = _
  rw [hc, hW]
  rfl

/-- **The from-zero solve at the fresh start** is the harmonic mean of the solved charges through
the start productions: for productive components at positive charges and shares, positive start
charges `γ°` and positive start shares `m^⊔`, `Γ̄(s_⊔) = k / Σ_i m^⊔_i/(γ°_i + Γ̄_i(s_i))`, with `k`
the number of components and `Γ̄_i(s_i)` the from-zero solve of the component `i` at its start. -/
theorem unionGraph_chargedLfp_none [Nonempty ι] {γ m : ∀ i, (G i).ProdFun} {γ₀ m₀ : ι → ℝ}
    (hγ : ∀ i, (G i).IsPositiveCharge (γ i)) (hγ₀ : ∀ i, 0 < γ₀ i)
    (hm : ∀ i, (G i).IsUnnormalizedShares (m i)) (hm₀ : ∀ i, 0 < m₀ i)
    (hprod : ∀ i, (G i).Productive) :
    (unionGraph G s).chargedLfp (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) none =
      Fintype.card ι / ∑ i, m₀ i * (γ₀ i + (G i).chargedLfp (γ i) (m i) (s i))⁻¹ := by
  have hU := ChargedLfp.isNonnegFixedPoint_chargedLfp
    (unionProdFun_pos G s hγ hγ₀) (unionProdFun_pos G s hm hm₀) (unionGraph_productive G s hprod)
  have h := hU.2 none
  rw [chargedPhiAtShares] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun (i : ι) _ => ?_
  have hc := unionGraph_prodCharge_none G s (unionProdFun G s γ γ₀)
    ((unionGraph G s).chargedLfp (unionProdFun G s γ γ₀) (unionProdFun G s m m₀)) i
  have hW := unionGraph_chargedLfp_some G s γ m γ₀ m₀ i (s i)
  change unionProdFun G s m m₀ none i * ((unionGraph G s).prodCharge _ _ (R := none) i)⁻¹ = _
  rw [hc, hW]
  rfl

/-- **The start row, normalised**: for productive components at positive charges and shares,
positive start charges `γ°` and positive start shares `m^⊔`, the chart of the start production `i`
is `(m^⊔_i/Γ̄^⊔_i) / Σ_j m^⊔_j/Γ̄^⊔_j`, with `Γ̄^⊔_i = γ°_i + Γ̄_i(s_i)` and `Γ̄_i(s_i)` the
from-zero solve of the component `i` at its start. -/
theorem unionGraph_chart_none_normalized [Nonempty ι] {γ m : ∀ i, (G i).ProdFun}
    {γ₀ m₀ : ι → ℝ} (hγ : ∀ i, (G i).IsPositiveCharge (γ i)) (hγ₀ : ∀ i, 0 < γ₀ i)
    (hm : ∀ i, (G i).IsUnnormalizedShares (m i)) (hm₀ : ∀ i, 0 < m₀ i)
    (hprod : ∀ i, (G i).Productive) (i : ι) :
    (unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) none i =
      m₀ i * (γ₀ i + (G i).chargedLfp (γ i) (m i) (s i))⁻¹ /
        ∑ j, m₀ j * (γ₀ j + (G j).chargedLfp (γ j) (m j) (s j))⁻¹ := by
  rw [unionGraph_chart_none_eq, unionGraph_chargedLfp_none G s hγ hγ₀ hm hm₀ hprod]
  have hk : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hw : 0 < γ₀ i + (G i).chargedLfp (γ i) (m i) (s i) :=
    add_pos_of_pos_of_nonneg (hγ₀ i) (ChargedLfp.chargedLfp_nonneg
      (fun R p => (hγ i R p).le) (fun R p => (hm i R p).le) _)
  field_simp

/-! ### The start shares realising mixture weights -/

omit [DecidableEq ι] [∀ i, DecidableEq (V i)] in
/-- Unfolding the start shares at the components' start from-zero solves. -/
theorem startShares_componentStartChargedLfp_apply (γ m : ∀ i, (G i).ProdFun)
    (γ₀ ν : ι → ℝ) (i : ι) :
    startShares γ₀ (componentStartChargedLfp G s γ m) ν i =
      Fintype.card ι * ν i * (γ₀ i + (G i).chargedLfp (γ i) (m i) (s i)) /
        ∑ j, ν j * (γ₀ j + (G j).chargedLfp (γ j) (m j) (s j)) :=
  rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (V i)] in
/-- At positive charges, share vectors and positive start charges, the production charge of
the start production to a component at the components' start from-zero solves, `γ°_i + Γ̄_i(s_i)`,
is positive. -/
theorem startProdCharge_componentStart_pos {γ m : ∀ i, (G i).ProdFun}
    (hγ : ∀ i, (G i).IsPositiveCharge (γ i)) (hm : ∀ i, (G i).IsShareVector (m i)) {γ₀ : ι → ℝ}
    (hγ₀ : ∀ i : ι, 0 < γ₀ i) (i : ι) :
    0 < γ₀ i + (G i).chargedLfp (γ i) (m i) (s i) :=
  add_pos_of_pos_of_nonneg (hγ₀ i) (ChargedLfp.chargedLfp_nonneg
    (fun R p => (hγ i R p).le) (fun R p => ((hm i).1 R p).le) _)

variable [Nonempty ι]

omit [DecidableEq ι] [∀ i, DecidableEq (V i)] in
/-- **The start shares realising mixture weights are positive**, at share vectors of the
admissible components, positive start charges and positive weights `ν`. -/
theorem startShares_componentStartChargedLfp_pos (γ m : ∀ i, (G i).ProdFun)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i)) (hm : ∀ i, (G i).IsShareVector (m i))
    {γ₀ : ι → ℝ} (hγ₀ : ∀ i : ι, 0 < γ₀ i) {ν : ι → ℝ} (hν : ∀ i : ι, 0 < ν i) (i : ι) :
    0 < startShares γ₀ (componentStartChargedLfp G s γ m) ν i := by
  have hw := startProdCharge_componentStart_pos G s (fun j => (hadm j).charge_pos) hm hγ₀
  rw [startShares_componentStartChargedLfp_apply]
  exact div_pos (mul_pos (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (hν i)) (hw i))
    (Finset.sum_pos (fun j _ => mul_pos (hν j) (hw j)) Finset.univ_nonempty)

omit [DecidableEq ι] [∀ i, DecidableEq (V i)] in
/-- **The start shares realising mixture weights sum to the number of components**, at share
vectors of the admissible components, positive start charges and positive weights `ν`. -/
theorem sum_startShares_componentStartChargedLfp (γ m : ∀ i, (G i).ProdFun)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i)) (hm : ∀ i, (G i).IsShareVector (m i))
    {γ₀ : ι → ℝ} (hγ₀ : ∀ i : ι, 0 < γ₀ i) {ν : ι → ℝ} (hν : ∀ i : ι, 0 < ν i) :
    ∑ i, startShares γ₀ (componentStartChargedLfp G s γ m) ν i = Fintype.card ι := by
  have hw := startProdCharge_componentStart_pos G s (fun j => (hadm j).charge_pos) hm hγ₀
  have hD : 0 < ∑ j, ν j * (γ₀ j + (G j).chargedLfp (γ j) (m j) (s j)) :=
    Finset.sum_pos (fun j _ => mul_pos (hν j) (hw j)) Finset.univ_nonempty
  simp only [startShares_componentStartChargedLfp_apply]
  rw [← Finset.sum_div]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  field_simp

/-- **The start shares realise the mixture weights**: at share vectors of the admissible components,
positive start charges `γ°` and mixture weights `ν` in the open simplex, the start row priced at the
start shares `startShares γ° (Γ̄_i(s_i))_i ν` is `ν`, with `Γ̄_i(s_i)` the from-zero solve of the
component `i` at its start. -/
theorem unionGraph_chart_none_startShares (γ m : ∀ i, (G i).ProdFun)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i)) (hm : ∀ i, (G i).IsShareVector (m i))
    {γ₀ : ι → ℝ} (hγ₀ : ∀ i : ι, 0 < γ₀ i) {ν : ι → ℝ} (hν : ∀ i : ι, 0 < ν i)
    (hν1 : ∑ i, ν i = 1) (i : ι) :
    (unionGraph G s).chart (unionProdFun G s γ γ₀)
      (unionProdFun G s m (startShares γ₀ (componentStartChargedLfp G s γ m) ν)) none i =
        ν i := by
  have hγ : ∀ i, (G i).IsPositiveCharge (γ i) := fun i => (hadm i).charge_pos
  set w : ι → ℝ := fun i => γ₀ i + (G i).chargedLfp (γ i) (m i) (s i) with hw_def
  have hw : ∀ j, 0 < w j := startProdCharge_componentStart_pos G s hγ hm hγ₀
  set D : ℝ := ∑ j, ν j * w j with hD_def
  have hD : 0 < D := Finset.sum_pos (fun j _ => mul_pos (hν j) (hw j)) Finset.univ_nonempty
  have hss : ∀ i, startShares γ₀ (componentStartChargedLfp G s γ m) ν i =
      Fintype.card ι * ν i * w i / D := fun i => rfl
  have hS : ∑ j, startShares γ₀ (componentStartChargedLfp G s γ m) ν j * (w j)⁻¹ =
      Fintype.card ι / D := by
    simp only [hss]
    have : ∀ j, Fintype.card ι * ν j * w j / D * (w j)⁻¹ = Fintype.card ι / D * ν j := by
      intro j
      have := (hw j).ne'
      field_simp
    simp_rw [this]
    rw [← Finset.mul_sum, hν1, mul_one]
  rw [unionGraph_chart_none_normalized G s hγ hγ₀ (fun i => (hm i).1)
    (startShares_componentStartChargedLfp_pos G s γ m hadm hm hγ₀ hν)
    (fun i => (hadm i).productive) i, hS, hss,
    show γ₀ i + (G i).chargedLfp (γ i) (m i) (s i) = w i from rfl]
  have := (hw i).ne'
  field_simp

/-- **Exactly one start share vector realises given mixture weights**: at share vectors of the
admissible components, positive start charges `γ°` and mixture weights `ν` in the open simplex,
exactly one start share vector (positive, summing to the number of components) prices the start row
at `ν`; it is `startShares γ° (Γ̄_i(s_i))_i ν` (`Skeleton.unionGraph_chart_none_startShares`), with
`Γ̄_i(s_i)` the from-zero solve of the component `i` at its start. -/
theorem existsUnique_startShares_unionGraph_chart_none (γ m : ∀ i, (G i).ProdFun)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i)) (hm : ∀ i, (G i).IsShareVector (m i))
    {γ₀ : ι → ℝ} (hγ₀ : ∀ i : ι, 0 < γ₀ i) {ν : ι → ℝ} (hν : ∀ i : ι, 0 < ν i)
    (hν1 : ∑ i, ν i = 1) :
    ∃! m₀ : ι → ℝ, ((∀ i : ι, 0 < m₀ i) ∧ ∑ i, m₀ i = Fintype.card ι) ∧
      ∀ i : ι,
        (unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) none i = ν i := by
  have hγ : ∀ i, (G i).IsPositiveCharge (γ i) := fun i => (hadm i).charge_pos
  set w : ι → ℝ := fun i => γ₀ i + (G i).chargedLfp (γ i) (m i) (s i) with hw_def
  have hw : ∀ j, 0 < w j := startProdCharge_componentStart_pos G s hγ hm hγ₀
  set D : ℝ := ∑ j, ν j * w j with hD_def
  have hD : 0 < D := Finset.sum_pos (fun j _ => mul_pos (hν j) (hw j)) Finset.univ_nonempty
  have hss : ∀ i, startShares γ₀ (componentStartChargedLfp G s γ m) ν i =
      Fintype.card ι * ν i * w i / D := fun i => rfl
  refine ⟨startShares γ₀ (componentStartChargedLfp G s γ m) ν,
    ⟨⟨startShares_componentStartChargedLfp_pos G s γ m hadm hm hγ₀ hν,
      sum_startShares_componentStartChargedLfp G s γ m hadm hm hγ₀ hν⟩,
      unionGraph_chart_none_startShares G s γ m hadm hm hγ₀ hν hν1⟩, ?_⟩
  rintro m₀ ⟨⟨hm₀, hm₀s⟩, hm₀ν⟩
  funext i
  set S : ℝ := ∑ j, m₀ j * (w j)⁻¹ with hS_def
  have hSpos : 0 < S :=
    Finset.sum_pos (fun j _ => mul_pos (hm₀ j) (inv_pos.2 (hw j))) Finset.univ_nonempty
  have hm₀eq : ∀ j, m₀ j = ν j * S * w j := by
    intro j
    have h := hm₀ν j
    rw [unionGraph_chart_none_normalized G s hγ hγ₀ (fun i => (hm i).1) hm₀
      (fun i => (hadm i).productive) j, ← hS_def,
      show γ₀ j + (G j).chargedLfp (γ j) (m j) (s j) = w j from rfl] at h
    have := (hw j).ne'
    rw [← h]
    field_simp
  have hSD : S * D = Fintype.card ι := by
    rw [← hm₀s, hD_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hm₀eq j]; ring
  rw [hss, hm₀eq i, ← hSD]
  field_simp

end Skeleton

end PricedGrammars
