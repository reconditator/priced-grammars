/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.PerNodeRateFloor
public import PricedGrammars.Skeleton.RunRepeatPeeling
import Mathlib.Algebra.Order.Star.Real

/-!
# The per-node rates of all completed returns are capped by those of the short ones

Cutting repeated rules out of a completed return splits it into a shorter return at the same rule
and a return of positive size at a rule on its path, or at a rule reached from a reference hanging
off the path. The per-node rate of the whole is a weighted average of the two pieces' rates. So on a
productive grammar at strictly positive rows, over a family of components closed under taking
hanging pieces, every completed return turns no faster than the fastest *short* one — of size at
most `card V · runStepBound G`, a bound fixed by the grammar. The short returns realise finitely
many rates, so that ceiling is attained.

The same peeling on complete derivations caps the likelihood of a derivation from `s` by
`e^{M|τ| + c}`, `M` the ceiling over the components reached from `s`.

## Main definitions

* `Skeleton.shortRateSet` — the per-node rates of the completed returns of positive size, at
  most a given size, at the rules of the components of a family.

## Main results

* `PricedGrammars.StructureChange.BlockLift`'s `BlockLift.Fragment.finite_setOf_order_le` —
  finitely many
  fragments have at most `B` production nodes.
* `Skeleton.shortRateSet_finite` — finitely many short rates.
* `Skeleton.log_nodeProd_le_of_shortRate` — **the ceiling on returns**: on a productive grammar at
  strictly positive rows, over a family of components closed under hanging pieces, if every short
  return of positive size turns at a rate at most `M`, every completed return `ρ` has
  `ln u_ρ ≤ M |ρ|`.
* `Skeleton.log_prob_le_of_shortRate` — **the ceiling on derivations**: on a productive grammar at
  proper, strictly positive rows, if every short return of positive size in a component reached from
  `s` turns at a rate at most `M`, every derivation `τ` from `s` has `ln Q(τ) ≤ M |τ| + |M| b` with
  `b = repeatFreeBound G (card V)`.

## Modeling decisions

* **Families of components** are sets of finsets of rules, each the component
  `Condensation.component G Y` of
  every one of its members, closed under the components of rules reached from a hanging target
  (`Skeleton.IsHangingTarget`). Two such families are the components reached from a start
  (`Skeleton.reachedComponents`, here) and the components hanging below one cyclic component
  (`Skeleton.hangingComponents`, in
  `PricedGrammars.DerivationLaw.Census.RigidOrderOneGap`).
* **Pricing coordinates.** The rows `Q` are the caller's, strictly positive (and proper where a
  likelihood is capped by `1`); nothing is formed from them.

## Scope

The ceilings are stated against the short returns; which short return attains the maximum is not
identified, and no lower bound is proved here. The size bound for "short" is crude.

## Tags

completed return, per-node rate, peeling, ceiling, finiteness
-/

@[expose] public section

namespace PricedGrammars

namespace BlockLift

namespace Fragment

variable {V : Type*} [Fintype V] {G : Skeleton V}

end Fragment

end BlockLift

namespace Skeleton

open BlockLift Condensation

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The short rates of a family of components**: the per-node rates of the completed returns of
positive size at most `B`, at the rules of the components in `𝒟`, inside those components. -/
def shortRateSet (G : Skeleton V) (Q : G.ProdFun) (𝒟 : Set (Finset V)) (B : ℕ) : Set ℝ :=
  {r | ∃ D ∈ 𝒟, ∃ X ∈ D, ∃ σ : G.CompletedReturn D X, 0 < σ.size ∧ σ.size ≤ B ∧
    σ.perNodeRate Q = r}

/-- **Finitely many short rates.** -/
theorem shortRateSet_finite (Q : G.ProdFun) (𝒟 : Set (Finset V)) (B : ℕ) :
    (G.shortRateSet Q 𝒟 B).Finite := by
  refine (Set.finite_iUnion fun X : V =>
    (Fragment.finite_setOf_order_le (G := G) B X).image
      (fun β => Real.log (Fragment.nodeProd Q β) / β.order)).subset ?_
  rintro r ⟨D, -, X, -, σ, -, hσ, rfl⟩
  exact Set.mem_iUnion.2 ⟨X, σ.toFragment, hσ, rfl⟩

variable [DecidableEq V]

/-- **The ceiling on returns.** On a grammar whose rules are all productive, at
strictly positive rows, let `𝒟` be a family of components — each the component of each of its
members — closed under the components of rules reached from a hanging target. If every completed
return of positive size at most `card V · runStepBound G` at a rule of a component of `𝒟`, inside
it, has per-node rate at most `M`, then every completed return `ρ` at a rule of a component of `𝒟`,
inside it, has `ln u_ρ ≤ M |ρ|`. -/
theorem log_nodeProd_le_of_shortRate (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (𝒟 : Set (Finset V)) (hcls : ∀ D ∈ 𝒟, ∀ Y ∈ D, component G Y = D)
    (hclo : ∀ D ∈ 𝒟, ∀ T', G.IsHangingTarget D T' →
      ∀ Y, Relation.ReflTransGen (Refs G) T' Y → component G Y ∈ 𝒟)
    {M : ℝ} (hM : ∀ r ∈ G.shortRateSet Q 𝒟 (Fintype.card V * runStepBound G), r ≤ M) :
    ∀ D ∈ 𝒟, ∀ Y ∈ D, ∀ ρ : G.CompletedReturn D Y,
      Real.log (Fragment.nodeProd Q ρ.toFragment) ≤ M * ρ.size := by
  suffices h : ∀ n : ℕ, ∀ D ∈ 𝒟, ∀ Y ∈ D, ∀ ρ : G.CompletedReturn D Y, ρ.size ≤ n →
      Real.log (Fragment.nodeProd Q ρ.toFragment) ≤ M * ρ.size from
    fun D hD Y hY ρ => h ρ.size D hD Y hY ρ le_rfl
  intro n
  induction n with
  | zero =>
      intro D hD Y hY ρ hρ
      have h0 : ρ.size = 0 := Nat.le_zero.1 hρ
      have h1 : Fragment.nodeProd Q ρ.toFragment = 1 :=
        CompletedRun.nodeProd_of_size_eq_zero Q ρ.toCompletedRun h0
      rw [h1, Real.log_one, h0]
      simp
  | succ n ih =>
      intro D hD Y hY ρ hρ
      rcases CompletedRun.peel_or_bound hG ρ.size ρ.toCompletedRun le_rfl with
        ⟨X, σ, l', hX, hσ, hl', hsz, hpr⟩ | ⟨hb, hnd⟩
      · have hsz' : ρ.size = σ.size + l'.size := hsz
        have hD' : component G X ∈ 𝒟 := by
          rcases hX with h | ⟨T', hT', hTX⟩
          · rw [hcls D hD X h]
            exact hD
          · exact hclo D hD T' hT' X hTX
        have h1 := ih (component G X) hD' X (mem_component_self G X) σ (by omega)
        have h2 := ih D hD Y hY l'.toCompletedReturn (by simp; omega)
        have hp : Fragment.nodeProd Q ρ.toFragment =
            Fragment.nodeProd Q σ.toFragment * Fragment.nodeProd Q l'.toFragment := hpr Q
        rw [hp, Real.log_mul (Fragment.nodeProd_pos hQ _).ne' (Fragment.nodeProd_pos hQ _).ne',
          hsz']
        change _ ≤ _ * (((σ.size + l'.size : ℕ) : ℝ))
        push_cast
        change Real.log (Fragment.nodeProd Q l'.toFragment) ≤ M * (l'.size : ℝ) at h2
        nlinarith
      · rcases Nat.eq_zero_or_pos ρ.size with h0 | hpos
        · have h1 : Fragment.nodeProd Q ρ.toFragment = 1 :=
            CompletedRun.nodeProd_of_size_eq_zero Q ρ.toCompletedRun h0
          rw [h1, Real.log_one, h0]
          simp
        · have hlen := hnd.length_le_card
          have hB : ρ.size ≤ Fintype.card V * runStepBound G :=
            hb.trans (Nat.mul_le_mul_right _ hlen)
          have hr := hM _ ⟨D, hD, Y, hY, ρ, hpos, hB, rfl⟩
          have hν : (0 : ℝ) < ρ.size := by exact_mod_cast hpos
          rw [CompletedReturn.perNodeRate, div_le_iff₀ hν] at hr
          linarith

/-- **The components reached from a start**: the components of the rules of the down-closure of
`s`. -/
def reachedComponents (G : Skeleton V) (s : V) : Set (Finset V) :=
  {D | ∃ X ∈ Condensation.downClosure G s, component G X = D}

/-- Each reached component is the component of each of its members. -/
theorem component_eq_of_mem_reachedComponents {s : V} :
    ∀ D ∈ G.reachedComponents s, ∀ Y ∈ D, component G Y = D := by
  rintro D ⟨X, -, rfl⟩ Y hY
  exact component_eq_of_mem G hY

/-- The reached components are closed under the components reached from a hanging target. -/
theorem component_mem_reachedComponents_of_isHangingTarget {s : V} :
    ∀ D ∈ G.reachedComponents s, ∀ T', G.IsHangingTarget D T' →
      ∀ Y, Relation.ReflTransGen (Refs G) T' Y → component G Y ∈ G.reachedComponents s := by
  rintro D ⟨X, hX, rfl⟩ T' ⟨W, hW, p, T₀, i₀, i', -, -⟩ Y hY
  refine ⟨Y, ?_, rfl⟩
  have hsX : Relation.ReflTransGen (Refs G) s X := by
    rcases (mem_downClosure G s X).1 hX with h | h
    · exact h ▸ .refl
    · exact h.to_reflTransGen
  have hXW : Relation.ReflTransGen (Refs G) X W := by
    rcases (mem_component_iff G X W).1 hW with h | h
    · exact h ▸ .refl
    · exact h.1.to_reflTransGen
  have hWT : Refs G W T' := ⟨p, (Fin.pos i').ne'⟩
  have hsY := hsX.trans (hXW.trans ((Relation.ReflTransGen.single hWT).trans hY))
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hsY with h | h
  · exact (mem_downClosure G s Y).2 (Or.inl h)
  · exact (mem_downClosure G s Y).2 (Or.inr h)

/-- **The ceiling on derivations.** On a grammar whose rules are all productive, at
proper, strictly positive rows, if every completed return of positive size at most
`card V · runStepBound G` at a rule of a component reached from `s`, inside it, has per-node rate at
most `M`, then every derivation `τ` from `s` has `ln Q(τ) ≤ M |τ| + |M| b`,
`b = repeatFreeBound G (card V)`. -/
theorem log_prob_le_of_shortRate (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (s : V) {M : ℝ}
    (hM : ∀ r ∈ G.shortRateSet Q (G.reachedComponents s) (Fintype.card V * runStepBound G),
      r ≤ M) :
    ∀ τ : G.Derivation s, Real.log (τ.prob Q) ≤
      M * DerivationLaw.nodeCount τ + |M| * repeatFreeBound G (Fintype.card V) := by
  have hret := log_nodeProd_le_of_shortRate hG hQ (G.reachedComponents s)
    component_eq_of_mem_reachedComponents component_mem_reachedComponents_of_isHangingTarget hM
  suffices h : ∀ n : ℕ, ∀ τ : G.Derivation s, DerivationLaw.nodeCount τ ≤ n →
      Real.log (τ.prob Q) ≤
        M * DerivationLaw.nodeCount τ + |M| * repeatFreeBound G (Fintype.card V) from
    fun τ => h _ τ le_rfl
  intro n
  induction n with
  | zero =>
      intro τ hτ
      have hp1 := EntropyLedger.prob_le_one hQp τ
      have hp0 := RootConditioning.prob_pos hQ τ
      have : Real.log (τ.prob Q) ≤ 0 := Real.log_nonpos hp0.le hp1
      rw [Nat.le_zero.1 hτ]
      have : 0 ≤ |M| * (repeatFreeBound G (Fintype.card V) : ℝ) :=
        mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      push_cast
      linarith
  | succ n ih =>
      intro τ hτ
      by_cases hrep : RepeatsRule τ
      · obtain ⟨X, σ, τ', hX, hσ, hn, hp⟩ := exists_peel_of_repeatsRule τ hrep
        have hXs : X ∈ Condensation.downClosure G s := (mem_downClosure G s X).2 hX
        have h1 := hret (component G X) ⟨X, hXs, rfl⟩ X (mem_component_self G X) σ
        have h2 := ih τ' (by omega)
        rw [hp Q, Real.log_mul (Fragment.nodeProd_pos hQ _).ne' (RootConditioning.prob_pos hQ
            _).ne', hn]
        push_cast
        nlinarith
      · have hb := nodeCount_le_of_not_repeatsRule τ hrep
        have hp1 := EntropyLedger.prob_le_one hQp τ
        have hp0 := RootConditioning.prob_pos hQ τ
        have hlog : Real.log (τ.prob Q) ≤ 0 := Real.log_nonpos hp0.le hp1
        have hb' : (DerivationLaw.nodeCount τ : ℝ) ≤ repeatFreeBound G (Fintype.card V) := by
          exact_mod_cast hb
        have h1 : -(|M| * DerivationLaw.nodeCount τ) ≤ M * DerivationLaw.nodeCount τ := by
          have := neg_abs_le M
          have h0 : (0 : ℝ) ≤ DerivationLaw.nodeCount τ := Nat.cast_nonneg _
          nlinarith
        have h2 : |M| * (DerivationLaw.nodeCount τ : ℝ) ≤
            |M| * repeatFreeBound G (Fintype.card V) :=
          mul_le_mul_of_nonneg_left hb' (abs_nonneg M)
        linarith

end Skeleton

end PricedGrammars
