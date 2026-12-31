/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.PerNodeRateFloor
public import PricedGrammars.DerivationLaw.Census.PressureRenewalStrict
public import PricedGrammars.Skeleton.RunRepeatPeeling
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic

/-!
# Below a non-rigid component, every completed return turns strictly slower than the component

Let `C` be a cyclic component of a productive grammar and `Q` proper, strictly positive rows.
Each completed return `σ` met in this file turns at the rate `r = ln(u_σ)/|σ|` strictly below the
pressure `𝒫_W(1)` at some rule `W` of `C`, in three situations:

* **`C` is re-entered twice by a production** (a branching component): a rejoining fragment fills
  pairs injectively, and pumping `σ` along a derivation from `W` reaching its rule gives a
  geometric family whose transform blows up just below `e^{-r}` (`σ` at any rule reached from
  `W`);
* **`C` is re-entered at most once and not rigid**, `σ` a return inside `C`: some rule of `C`
  either carries two staying productions or a stay referencing outside `C` a rule with two
  derivations; from either, two distinct completed returns of one path length are built, one of
  them a graft power of `σ`;
* **`C` is re-entered at most once**, `σ` at a rule reached from a reference hanging off a stay of
  `C`: pumping `σ` inside the hanging derivation gives completed returns at a rule of `C` of one
  path length whose sizes and factors grow geometrically at the rate `r`.

## Main definitions

* `Skeleton.CompletedReturn.graftPow` — a completed return grafted onto itself `k` times.

## Main results

* `Skeleton.CompletedReturn.size_graftPow`, `nodeProd_graftPow`, `pathLength_graftPow`,
  `perNodeRate_graftPow` — sizes are multiplied by `k`, factors are raised to the power `k`, a path
  length `ℓ` becomes `k (ℓ − 1) + 1`, and for `0 < k` per-node rates are kept.
* `Skeleton.entersTwice_or_cases_of_not_isRigid` — a non-rigid cyclic component is re-entered
  twice, or carries two staying productions at a rule, or a stay referencing outside the component a
  rule with two derivations.
* `Skeleton.perNodeRate_lt_pressure_of_entersTwice`,
  `Skeleton.perNodeRate_lt_pressure_of_not_isRigid`,
  `Skeleton.perNodeRate_lt_pressure_of_isHangingTarget` — the three strict comparisons.

## Modeling decisions

* **Pricing coordinates.** The rows are the caller's; the constructions are combinatorics of
  derivations and fragments, and the comparisons go through the size transform of
  `PricedGrammars.DerivationLaw.Census.PressureRenewalStrict`.
* **Rigidity** is `Condensation.IsRigid`; the case split reads its negation conjunct by conjunct.

## Scope

Each statement compares one completed return with the pressure; the uniform comparison with the
supremum of the per-node rates needs the ceiling of
`PricedGrammars.DerivationLaw.Census.ReturnRateCeiling`
and is `Skeleton.heaviestPerNodeRate_lt_componentPressure` in
`PricedGrammars.DerivationLaw.Census.RigidOrderOneGap`. No witness grammar is built here.

## Tags

non-rigid component, completed return, per-node rate, pressure, strict inequality
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open BlockLift Condensation

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace CompletedReturn

variable [DecidableEq V] {C : Finset V} {R : V}

/-- **A completed return grafted onto itself `k` times**; the degenerate return at `k = 0`. -/
noncomputable def graftPow (ρ : G.CompletedReturn C R) : ℕ → G.CompletedReturn C R
  | 0 => bare ρ.root_mem
  | k + 1 => ρ.graft (graftPow ρ k)

/-- Sizes multiply under graft powers. -/
theorem size_graftPow (ρ : G.CompletedReturn C R) (k : ℕ) : (ρ.graftPow k).size = k * ρ.size := by
  induction k with
  | zero => simp [graftPow]
  | succ k ih => rw [graftPow, size_graft, ih]; ring

/-- The product of the values of `Q` over the production nodes of the `k`-th graft power of a return
is the `k`-th power of the product over the return. -/
theorem nodeProd_graftPow (Q : G.ProdFun) (ρ : G.CompletedReturn C R) (k : ℕ) :
    Fragment.nodeProd Q (ρ.graftPow k).toFragment = Fragment.nodeProd Q ρ.toFragment ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [graftPow, nodeProd_graft, ih]; ring

omit [DecidableEq V] in
/-- The path length of a completed return is at least `1`. -/
theorem one_le_pathLength (ρ : G.CompletedReturn C R) : 1 ≤ ρ.pathLength :=
  List.length_pos_of_mem (Fragment.root_mem_pathRules ρ.toFragment ρ.targetHole)

omit [DecidableEq V] in
/-- A completed return of positive size has path length at least `2`. -/
theorem two_le_pathLength (ρ : G.CompletedReturn C R) (h : 0 < ρ.size) : 2 ≤ ρ.pathLength := by
  obtain ⟨β, u, hs, hpm⟩ := ρ
  cases β with
  | hole _ => exact absurd h (by simp [size])
  | node p ch => exact Fragment.two_le_length_pathRules_node p ch u

/-- Path lengths of graft powers: `k (ℓ − 1) + 1`, `ℓ` the path length of the return. -/
theorem pathLength_graftPow (ρ : G.CompletedReturn C R) (k : ℕ) :
    (ρ.graftPow k).pathLength = k * (ρ.pathLength - 1) + 1 := by
  induction k with
  | zero => simp only [graftPow, zero_mul, zero_add]; rfl
  | succ k ih =>
      have h := pathLength_graft ρ (ρ.graftPow k)
      have h1 := one_le_pathLength ρ
      rw [ih] at h
      change (ρ.graft (ρ.graftPow k)).pathLength = _
      have : (k + 1) * (ρ.pathLength - 1) = k * (ρ.pathLength - 1) + (ρ.pathLength - 1) := by
        ring
      omega

/-- Splicing into a graft power of positive exponent starts with the return itself. -/
theorem splice_graftPow_succ (ρ : G.CompletedReturn C R) (k : ℕ) (w : G.Derivation R) :
    (ρ.graftPow (k + 1)).splice w = ρ.splice ((ρ.graftPow k).splice w) :=
  splice_graft ρ (ρ.graftPow k) w

/-- **Graft powers of positive exponent keep the per-node rate.** -/
theorem perNodeRate_graftPow (Q : G.ProdFun) (ρ : G.CompletedReturn C R) {k : ℕ} (hk : 0 < k) :
    (ρ.graftPow k).perNodeRate Q = ρ.perNodeRate Q := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [perNodeRate, perNodeRate, nodeProd_graftPow, size_graftPow, Real.log_pow]
  push_cast
  rw [mul_div_mul_left _ _ hk']

end CompletedReturn

section Runs

variable [DecidableEq V]

omit [DecidableEq V] in
/-- A chain of references gives a completed run inside all rules, once every rule is productive. -/
theorem exists_completedRun_univ_of_reflTransGen (hG : G.Productive) {A B : V}
    (h : Relation.ReflTransGen (Refs G) A B) : Nonempty (G.CompletedRun Finset.univ A B) := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
  · subst h
    exact ⟨CompletedRun.bare (Finset.mem_univ _)⟩
  · obtain ⟨l, -⟩ := exists_completedRun_of_transGen
      (fun S => (G.nonempty_derivation_of_isProductive (hG S)).some)
      (transGen_stepsWithin_univ h)
    exact ⟨l⟩

/-- The path length of a composition of runs is one less than the sum of the path lengths. -/
theorem CompletedRun.length_pathRules_comp {D : Finset V} {A T U : V}
    (l : G.CompletedRun D A T) (m : G.CompletedRun D T U) :
    ((l.comp m).toFragment.pathRules (l.comp m).targetHole).length + 1 =
      (l.toFragment.pathRules l.targetHole).length + (m.toFragment.pathRules m.targetHole).length
          := by
  have h := Fragment.pathRules_plugHole l.toFragment l.targetHole m.toFragment
    (fun S => Fragment.hole S) m.targetHole
  have hpos := List.length_pos_of_mem (Fragment.root_mem_pathRules m.toFragment m.targetHole)
  change ((l.toFragment.plugAt l.targetHole m.toFragment fun S => Fragment.hole S).pathRules
      (l.toFragment.plugHole l.targetHole m.toFragment (fun S => Fragment.hole S)
          m.targetHole)).length
      + 1 = _
  rw [h, List.length_append, List.length_tail]
  omega

/-- Two runs into a fixed run, whose splices never agree, give compositions whose splices never
agree. -/
theorem CompletedRun.splice_comp_ne {D : Finset V} {X T : V} (l : G.CompletedRun D X T)
    {e e' : G.CompletedRun D T X} (h : ∀ a b, e.splice a ≠ e'.splice b) (a b : G.Derivation X) :
    (l.comp e).splice a ≠ (l.comp e').splice b := by
  rw [CompletedRun.splice_comp, CompletedRun.splice_comp]
  intro hab
  exact h a b (Fragment.spliceAt_injective l.toFragment l.targetHole l.unique_hole hab)

end Runs

section Cases

variable [DecidableEq V]

omit [DecidableEq V] in
/-- A production keeping two reference occurrences inside a component re-enters the component
twice. -/
theorem entersTwice_of_two_le_sum {C : Finset V} {S : V} (hS : S ∈ C) (p : G.Production S)
    (h : 2 ≤ ∑ U ∈ C, G.mult S p U) : G.EntersTwice C := by
  classical
  by_cases hbig : ∃ U ∈ C, 2 ≤ G.mult S p U
  · obtain ⟨U, hU, hU2⟩ := hbig
    refine ⟨S, hS, p, U, ⟨0, by omega⟩, U, ⟨1, by omega⟩, hU, hU, ?_⟩
    simp
  · push Not at hbig
    have hle : ∑ U ∈ C.filter (fun U => G.mult S p U ≠ 0), G.mult S p U
        ≤ (C.filter (fun U => G.mult S p U ≠ 0)).card := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) (by simp)
      intro U hU
      have := hbig U (Finset.mem_filter.mp hU).1
      omega
    have hsum : ∑ U ∈ C.filter (fun U => G.mult S p U ≠ 0), G.mult S p U
        = ∑ U ∈ C, G.mult S p U := Finset.sum_filter_ne_zero _
    have hcard : 1 < (C.filter (fun U => G.mult S p U ≠ 0)).card := by omega
    obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨hU₁mem, hU₁ne⟩ := Finset.mem_filter.mp hU₁
    obtain ⟨hU₂mem, hU₂ne⟩ := Finset.mem_filter.mp hU₂
    refine ⟨S, hS, p, U₁, ⟨0, Nat.pos_of_ne_zero hU₁ne⟩, U₂, ⟨0, Nat.pos_of_ne_zero hU₂ne⟩,
      hU₁mem, hU₂mem, ?_⟩
    intro h
    exact hne (congrArg Sigma.fst h)

/-- **The failures of rigidity.** A non-rigid cyclic component of a productive grammar is re-entered
twice by a production, or carries two distinct staying productions at one of its rules, or
carries a stay that references, outside the component, a rule with two distinct derivations. -/
theorem entersTwice_or_cases_of_not_isRigid (hG : G.Productive) {C : Finset V}
    (hC : C ∈ cycComponents G) (hnr : ¬ IsRigid G C) :
    G.EntersTwice C ∨
      (∃ T ∈ C, ∃ (p q : G.Production T), p ≠ q ∧ ∃ (Tp : V) (_ : Fin (G.mult T p Tp)) (Tq : V)
        (_ : Fin (G.mult T q Tq)), Tp ∈ C ∧ Tq ∈ C) ∨
      (∃ T ∈ C, ∃ (p : G.Production T) (Tp : V) (_ : Fin (G.mult T p Tp)) (S : V)
        (_ : Fin (G.mult T p S)), Tp ∈ C ∧ S ∉ C ∧ ∃ w₁ w₂ : G.Derivation S, w₁ ≠ w₂) := by
  have hsplit : (¬ ∀ R ∈ C, IsLinearComponent G R) ∨ (¬ ∀ R ∈ C, ∃! p : G.Production R, IsStay G R
      p) ∨
      ¬ (∀ R ∈ C, ∀ p : G.Production R, IsStay G R p → ∀ S ∉ C, G.mult R p S ≠ 0 →
        Nonempty (Unique (G.Derivation S))) := by
    by_contra hcon
    push Not at hcon
    exact hnr ⟨hC, hcon.1, hcon.2.1, hcon.2.2⟩
  rcases hsplit with h | h | h
  · left
    push Not at h
    obtain ⟨R, hRC, hnlin⟩ := h
    have hCeq : component G R = C := CensusShape.component_eq_of_mem_cycComponents hC hRC
    have hnac : ¬ IsAcyclicComponent G R
        := CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hRC
    have h2 : ¬ ∀ S ∈ component G R, ∀ p : G.Production S, stayMult G S p ≤ 1 := fun hh => hnlin
        ⟨hnac,
        hh⟩
    push Not at h2
    obtain ⟨S, hSmem, p, hp2⟩ := h2
    have hSC : S ∈ C := hCeq ▸ hSmem
    have hcompS : component G S = C := CensusShape.component_eq_of_mem_cycComponents hC hSC
    have hstay : 2 ≤ ∑ U ∈ C, G.mult S p U := by
      have hsm : stayMult G S p = ∑ U ∈ component G S, G.mult S p U := rfl
      rw [hcompS] at hsm
      omega
    exact entersTwice_of_two_le_sum hSC p hstay
  · right; left
    push Not at h
    obtain ⟨R, hRC, hnu⟩ := h
    have hCeq : component G R = C := CensusShape.component_eq_of_mem_cycComponents hC hRC
    obtain ⟨p, Tp, hTp, hmp⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hRC
    have hp : IsStay G R p := ⟨Tp, hCeq ▸ hTp, hmp⟩
    have h2 : ∃ q : G.Production R, IsStay G R q ∧ q ≠ p := by
      by_contra hc
      push Not at hc
      exact hnu ⟨p, hp, fun y hy => hc y hy⟩
    obtain ⟨q, ⟨Tq, hTq, hmq⟩, hqp⟩ := h2
    exact ⟨R, hRC, p, q, hqp.symm, Tp, ⟨0, Nat.pos_of_ne_zero hmp⟩, Tq,
      ⟨0, Nat.pos_of_ne_zero hmq⟩, hTp, hCeq ▸ hTq⟩
  · right; right
    push Not at h
    obtain ⟨R, hRC, p, ⟨Tp, hTp, hmp⟩, S, hSC, hmult, hnu⟩ := h
    have hCeq : component G R = C := CensusShape.component_eq_of_mem_cycComponents hC hRC
    have hne : ∃ x y : G.Derivation S, x ≠ y := by
      obtain ⟨w₀⟩ := G.nonempty_derivation_of_isProductive (hG S)
      by_contra hc
      push Not at hc
      exact hnu.false ⟨⟨w₀⟩, fun a => hc a w₀⟩
    exact ⟨R, hRC, p, Tp, ⟨0, Nat.pos_of_ne_zero hmp⟩, S, ⟨0, Nat.pos_of_ne_zero hmult⟩,
      hCeq ▸ hTp, hSC, hne⟩

end Cases

section Strict

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **Two distinct returns of one path length, one a graft power of `σ`**, from two returns at the
rule of `σ` of one path length whose splices never agree. Here `G` is productive, the return `σ` has
positive size and the two given returns have path length at least two. -/
theorem exists_ne_graftPow_of_splice_ne (hG : G.Productive) {C : Finset V} {X : V}
    (σ : G.CompletedReturn C X) (hσ : 0 < σ.size) {π π' : G.CompletedReturn C X}
    (hπ : 2 ≤ π.pathLength) (hlen : π.pathLength = π'.pathLength)
    (hne : ∀ a b, π.splice a ≠ π'.splice b) :
    ∃ A B : G.CompletedReturn C X, A ≠ B ∧ A.pathLength = B.pathLength ∧ 0 < A.size ∧
      ∀ Q : G.ProdFun, A.perNodeRate Q = σ.perNodeRate Q := by
  classical
  obtain ⟨w⟩ := G.nonempty_derivation_of_isProductive (hG X)
  have hσl := σ.two_le_pathLength hσ
  set m := σ.pathLength - 1 with hmdef
  set L := π.pathLength - 1 with hLdef
  have hm : 0 < m := by omega
  have hL : 0 < L := by omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hB : π.graftPow m ≠ π'.graftPow m := by
    intro h
    have h2 := congrArg (fun ρ : G.CompletedReturn C X => ρ.splice w) h
    rw [hm', CompletedReturn.splice_graftPow_succ, CompletedReturn.splice_graftPow_succ] at h2
    exact hne _ _ h2
  set A := σ.graftPow L
  have hplA : A.pathLength = L * m + 1 := by
    rw [CompletedReturn.pathLength_graftPow]
  have hpl1 : (π.graftPow m).pathLength = L * m + 1 := by
    rw [CompletedReturn.pathLength_graftPow, mul_comm]
  have hpl2 : (π'.graftPow m).pathLength = L * m + 1 := by
    rw [CompletedReturn.pathLength_graftPow, mul_comm, ← hlen]
  have hsize : 0 < A.size := by
    rw [CompletedReturn.size_graftPow]
    exact Nat.mul_pos hL hσ
  have hrate : ∀ Q : G.ProdFun, A.perNodeRate Q = σ.perNodeRate Q := fun Q =>
    CompletedReturn.perNodeRate_graftPow Q σ hL
  by_cases hA : A = π.graftPow m
  · refine ⟨A, π'.graftPow m, ?_, by rw [hplA, hpl2], hsize, hrate⟩
    rw [hA]
    exact hB
  · exact ⟨A, π.graftPow m, hA, by rw [hplA, hpl1], hsize, hrate⟩

/-- A derivation for every rule of a productive grammar. -/
noncomputable def someDeriv (hG : G.Productive) (S : V) : G.Derivation S :=
  (G.nonempty_derivation_of_isProductive (hG S)).some

/-- **Inside a non-rigid component re-entered at most once, every completed return turns strictly
slower than the component.** At proper, strictly positive rows on a productive grammar, let
`C` be a cyclic component that is not rigid and that no production re-enters twice. Every completed
return of positive size at a rule `X` of `C`, inside `C`, has per-node rate strictly below
`𝒫_X(1)`. -/
theorem perNodeRate_lt_pressure_of_not_isRigid (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ cycComponents G)
    (hnr : ¬ IsRigid G C) (hE : ¬ G.EntersTwice C) {X : V} (hX : X ∈ C)
    (σ : G.CompletedReturn C X) (hσ : 0 < σ.size) :
    (σ.perNodeRate Q : EReal) < G.pressure Q X 1 := by
  suffices key : ∃ A B : G.CompletedReturn C X, A ≠ B ∧ A.pathLength = B.pathLength ∧
      0 < A.size ∧ ∀ Q : G.ProdFun, A.perNodeRate Q = σ.perNodeRate Q by
    obtain ⟨A, B, hAB, hlen, hA, hr⟩ := key
    rw [← hr Q]
    exact perNodeRate_lt_pressure_of_ne hG hQp hQ hE hAB hlen hA
  have w := someDeriv hG
  rcases entersTwice_or_cases_of_not_isRigid hG hC hnr with h | h | h
  · exact absurd h hE
  · -- two staying productions at a rule `T` of `C`
    obtain ⟨T, hT, p, q, hpq, Tp, ip, Tq, iq, hTp, hTq⟩ := h
    obtain ⟨l₁, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hX hT)
    obtain ⟨lp, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hTp hX)
    obtain ⟨lq, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hTq hX)
    obtain ⟨ep, -, -, hpathp, hsplp⟩ := CompletedRun.exists_cons hT p ip (fun U _ => w U) lp
    obtain ⟨eq, -, -, hpathq, hsplq⟩ := CompletedRun.exists_cons hT q iq (fun U _ => w U) lq
    have hneq : ∀ a b, ep.splice a ≠ eq.splice b := by
      intro a b hab
      obtain ⟨cha, ha, -⟩ := hsplp a
      obtain ⟨chb, hb, -⟩ := hsplq b
      rw [ha, hb] at hab
      exact hpq (Derivation.node.inj hab).1
    let πp := (l₁.comp ep).toCompletedReturn
    let πq := (l₁.comp eq).toCompletedReturn
    have hne1 : ∀ a b, πp.splice a ≠ πq.splice b := CompletedRun.splice_comp_ne l₁ hneq
    have hpos : 2 ≤ πp.pathLength := by
      have h1 := CompletedRun.length_pathRules_comp l₁ ep
      have h2 : 2 ≤ (ep.toFragment.pathRules ep.targetHole).length := by
        rw [hpathp, List.length_cons]
        have := List.length_pos_of_mem (Fragment.root_mem_pathRules lp.toFragment lp.targetHole)
        omega
      have h3 := List.length_pos_of_mem (Fragment.root_mem_pathRules l₁.toFragment l₁.targetHole)
      change 2 ≤ ((l₁.comp ep).toFragment.pathRules (l₁.comp ep).targetHole).length
      omega
    refine exists_ne_graftPow_of_splice_ne hG σ hσ (π := πp.graft πq) (π' := πq.graft πp) ?_ ?_ ?_
    · have := CompletedReturn.pathLength_graft πp πq
      have := πq.one_le_pathLength
      omega
    · have h1 := CompletedReturn.pathLength_graft πp πq
      have h2 := CompletedReturn.pathLength_graft πq πp
      omega
    · intro a b hab
      rw [CompletedReturn.splice_graft, CompletedReturn.splice_graft] at hab
      exact hne1 _ _ hab
  · -- a stay referencing outside `C` a rule with two derivations
    obtain ⟨T, hT, p, Tp, ip, S, j, hTp, hS, w₁, w₂, hw⟩ := h
    obtain ⟨l₁, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hX hT)
    obtain ⟨lp, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hTp hX)
    have hSTp : (⟨S, j⟩ : Σ U, Fin (G.mult T p U)) ≠ ⟨Tp, ip⟩ := by
      intro h
      have hST : S = Tp := congrArg Sigma.fst h
      exact hS (hST ▸ hTp)
    obtain ⟨e₁, -, -, hpath₁, hspl₁⟩ :=
      CompletedRun.exists_cons hT p ip (replaceChild (fun U _ => w U) j w₁) lp
    obtain ⟨e₂, -, -, hpath₂, hspl₂⟩ :=
      CompletedRun.exists_cons hT p ip (replaceChild (fun U _ => w U) j w₂) lp
    have hneq : ∀ a b, e₁.splice a ≠ e₂.splice b := by
      intro a b hab
      obtain ⟨cha, ha, hca⟩ := hspl₁ a
      obtain ⟨chb, hb, hcb⟩ := hspl₂ b
      rw [ha, hb] at hab
      have hch : cha = chb := eq_of_heq (Derivation.node.inj hab).2
      have h1 := hca S j hSTp
      have h2 := hcb S j hSTp
      rw [replaceChild_self] at h1 h2
      exact hw (h1.symm.trans ((congrFun (congrFun hch S) j).trans h2))
    let π₁ := (l₁.comp e₁).toCompletedReturn
    let π₂ := (l₁.comp e₂).toCompletedReturn
    have hl₁ := CompletedRun.length_pathRules_comp l₁ e₁
    have hl₂ := CompletedRun.length_pathRules_comp l₁ e₂
    have hlp := List.length_pos_of_mem (Fragment.root_mem_pathRules lp.toFragment lp.targetHole)
    have hl1 := List.length_pos_of_mem (Fragment.root_mem_pathRules l₁.toFragment l₁.targetHole)
    rw [hpath₁, List.length_cons] at hl₁
    rw [hpath₂, List.length_cons] at hl₂
    refine exists_ne_graftPow_of_splice_ne hG σ hσ (π := π₁) (π' := π₂) ?_ ?_
      (CompletedRun.splice_comp_ne l₁ hneq)
    · change 2 ≤ ((l₁.comp e₁).toFragment.pathRules (l₁.comp e₁).targetHole).length
      omega
    · change ((l₁.comp e₁).toFragment.pathRules (l₁.comp e₁).targetHole).length =
        ((l₁.comp e₂).toFragment.pathRules (l₁.comp e₂).targetHole).length
      omega

omit [DecidableEq V] in
/-- The derivations obtained by pumping a completed return along a run: sizes and likelihoods. -/
theorem pump_family {D D' : Finset V} {W X : V} (l : G.CompletedRun D W X)
    (σ : G.CompletedReturn D' X) (ω : G.Derivation X) (Q : G.ProdFun) (j : ℕ) :
    DerivationLaw.nodeCount (l.splice (σ.splice^[j] ω)) =
        (l.size + DerivationLaw.nodeCount ω) + j * σ.size ∧
      (l.splice (σ.splice^[j] ω)).prob Q =
        (Fragment.nodeProd Q l.toFragment * ω.prob Q) * Fragment.nodeProd Q σ.toFragment ^ j := by
  refine ⟨?_, ?_⟩
  · rw [CompletedRun.nodeCount_splice, CompletedReturn.nodeCount_iterate_splice]
    ring
  · rw [CompletedRun.prob_splice, CompletedReturn.prob_iterate_splice]
    ring

/-- **In a component re-entered twice, every completed return reached from a rule of the component
turns strictly slower than the component.** At proper, strictly positive rows on a productive
grammar, let `C` be a cyclic component some production re-enters twice and `W ∈ C`. Every completed
return of positive size at a rule reached from `W` has per-node rate strictly below `𝒫_W(1)`. -/
theorem perNodeRate_lt_pressure_of_entersTwice (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ cycComponents G)
    (hE : G.EntersTwice C) {W : V} (hW : W ∈ C) {X : V}
    (hX : Relation.ReflTransGen (Refs G) W X) {D : Finset V} (σ : G.CompletedReturn D X)
    (hσ : 0 < σ.size) : (σ.perNodeRate Q : EReal) < G.pressure Q W 1 := by
  have w := someDeriv hG
  obtain ⟨γ⟩ := exists_rejoin_of_entersTwice w hC hW hE
  obtain ⟨l⟩ := exists_completedRun_univ_of_reflTransGen hG hX
  have h := lt_pressure_of_rejoin_family hG hQp hQ γ (fun j => l.splice (σ.splice^[j] (w X)))
    hσ (fun j => (pump_family l σ (w X) Q j).1)
    (mul_pos (Fragment.nodeProd_pos hQ _) (RootConditioning.prob_pos hQ _))
    (Fragment.nodeProd_pos hQ σ.toFragment) (fun j => (pump_family l σ (w X) Q j).2)
  exact h

/-- **Below a component re-entered at most once, every completed return reached from a hanging
reference turns strictly slower than the component.** At proper, strictly positive rows on a
productive grammar, let `C` be a cyclic component no production re-enters twice and `T₀` a hanging
target of `C`. Every completed return of positive size at a rule reached from `T₀` has per-node rate
strictly below `𝒫_W(1)` at some rule `W` of `C`. -/
theorem perNodeRate_lt_pressure_of_isHangingTarget (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ cycComponents G)
    (hE : ¬ G.EntersTwice C) {T₀ : V} (hT₀ : G.IsHangingTarget C T₀) {X : V}
    (hX : Relation.ReflTransGen (Refs G) T₀ X) {D : Finset V} (σ : G.CompletedReturn D X)
    (hσ : 0 < σ.size) : ∃ W ∈ C, (σ.perNodeRate Q : EReal) < G.pressure Q W 1 := by
  have w := someDeriv hG
  obtain ⟨W, hW, p, T₀', i₀, i', hT₀', hne⟩ := hT₀
  obtain ⟨lT⟩ := exists_completedRun_univ_of_reflTransGen hG hX
  obtain ⟨rest, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hT₀' hW)
  set v : ℕ → G.Derivation T₀ := fun j => lT.splice (σ.splice^[j] (w X))
  set E := Finset.univ.erase (⟨T₀', i₀⟩ : Σ U, Fin (G.mult W p U))
  have hmem : (⟨T₀, i'⟩ : Σ U, Fin (G.mult W p U)) ∈ E :=
    Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩
  have hex := fun j => CompletedRun.exists_cons hW p i₀
    (replaceChild (fun U _ => w U) i' (v j)) rest
  choose ρr hsize hprod hpath _ using hex
  set E' := E.erase (⟨T₀, i'⟩ : Σ U, Fin (G.mult W p U))
  have hoff : ∀ j, ∀ c ∈ E', replaceChild (fun U _ => w U) i' (v j) c.1 c.2 = w c.1 :=
    fun j c hc => replaceChild_of_ne _ i' (v j) (Finset.ne_of_mem_erase hc)
  have hself : ∀ j, replaceChild (fun U _ => w U) i' (v j) T₀ i' = v j :=
    fun j => replaceChild_self _ i' (v j)
  set s₀ := 1 + ∑ c ∈ E', DerivationLaw.nodeCount (w c.1) + rest.size +
    (lT.size + DerivationLaw.nodeCount (w X))
  set n₀ := Q W p * (∏ c ∈ E', (w c.1).prob Q) * Fragment.nodeProd Q rest.toFragment *
    (Fragment.nodeProd Q lT.toFragment * (w X).prob Q)
  have hn₀ : 0 < n₀ := by
    refine mul_pos (mul_pos (mul_pos (hQ W p) (Finset.prod_pos fun c _ => RootConditioning.prob_pos
        hQ _))
      (Fragment.nodeProd_pos hQ _)) (mul_pos (Fragment.nodeProd_pos hQ _)
      (RootConditioning.prob_pos hQ _))
  have hfam := lt_pressure_of_returnFamily hG hQp hQ hE (fun j => (ρr j).toCompletedReturn)
    (fun i j => by
      change ((ρr i).toFragment.pathRules (ρr i).targetHole).length =
        ((ρr j).toFragment.pathRules (ρr j).targetHole).length
      rw [hpath i, hpath j])
    hσ (s₀ := s₀)
    (fun j => by
      change (ρr j).size = _
      rw [hsize j, ← Finset.add_sum_erase _ _ hmem, hself j,
        Finset.sum_congr rfl fun c hc => congrArg DerivationLaw.nodeCount (hoff j c hc),
        (pump_family lT σ (w X) Q j).1]
      ring)
    hn₀ (Fragment.nodeProd_pos hQ σ.toFragment)
    (fun j => by
      change Fragment.nodeProd Q (ρr j).toFragment = _
      rw [hprod j Q, ← Finset.mul_prod_erase _ _ hmem, hself j,
        Finset.prod_congr rfl fun c hc => congrArg (Derivation.prob Q) (hoff j c hc),
        (pump_family lT σ (w X) Q j).2]
      ring)
  exact ⟨W, hW, hfam⟩

end Strict

end Skeleton

end PricedGrammars
