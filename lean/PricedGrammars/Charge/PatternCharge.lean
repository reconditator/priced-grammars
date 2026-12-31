/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.DataFamily
public import PricedGrammars.Charge.FamilyContractInvariance

/-!
# A merge-invariant charge reads the total of the references, not their pattern

The *pattern* of a production is the multiset of its reference multiplicities: `A → ⟨A⟩⟨B⟩` has the
pattern `{1, 1}`, `U → ⟨U⟩⟨U⟩` the pattern `{2}`. A merge changes patterns even when it fuses no
components: where bisimilar rules lie on one cycle, identifying them turns the first production into
the second. So a cost family whose charge is a function of a production's surcharge and its pattern
is merge invariant only if the charge depends on the pattern through its total, the number of
references.

## Main definitions

* `Skeleton.pattern` — the multiset of the nonzero reference multiplicities of a production.
* `PatternCharge.fine`, `PatternCharge.coarse` — a start over a cycle of bisimilar rules, each with
  a production of a given pattern, and its merge onto one rule.

## Main results

* `PatternCharge.exists_merge` — when every multiplicity of the given pattern is positive, the merge
  of the first onto the second, which fuses no components.
* `UniformCostFamily.isDataFamily_of_isMergeInvariant_of_pattern` — a merge-invariant family whose
  charge is a function of surcharge and pattern is a data family: its charge is a function of the
  surcharge and the number of references.

## Modeling decisions

* A pattern leaves out the rules a production does not reference, so it is a finite multiset of
  positive numbers and does not depend on the size of the rule set.

## Scope

A charge that reads more of the references than their pattern, for instance the components they lie
in, is not treated here: `ComponentSpreadWitness` has a merge-invariant family of that kind
(`ComponentSpreadWitness.isMergeInvariant`).

## Tags

cost family, merge invariance, data charge, reference multiplicity
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

/-- **The pattern of a production**: the multiset of its reference multiplicities, over the rules it
references. -/
def Skeleton.pattern {V : Type*} [Fintype V] (G : Skeleton V) (R : V) (p : G.Production R) :
    Multiset ℕ :=
  (Finset.univ.filter fun S => G.mult R p S ≠ 0).val.map (G.mult R p)

/-- The total of a pattern is the number of references. -/
theorem Skeleton.sum_pattern {V : Type*} [Fintype V] (G : Skeleton V) (R : V)
    (p : G.Production R) : (G.pattern R p).sum = ∑ S, G.mult R p S := by
  change ∑ S ∈ Finset.univ.filter (fun S => G.mult R p S ≠ 0), G.mult R p S = _
  exact Finset.sum_filter_ne_zero _

/-- A pattern holds no zero. -/
theorem Skeleton.zero_notMem_pattern {V : Type*} [Fintype V] (G : Skeleton V) (R : V)
    (p : G.Production R) : 0 ∉ G.pattern R p := by
  intro h
  obtain ⟨S, hS, h0⟩ := Multiset.mem_map.1 h
  exact (Finset.mem_filter.1 hS).2 h0

namespace PatternCharge

open Skeleton

variable {r : ℕ} (k : Fin (r + 1) → ℕ) (c : ℝ) (hc : 0 ≤ c)

/-- **A start over a cycle of bisimilar rules**: the start `none` has a production referencing the
rule `some 0` once; every rule `some i` has a production of surcharge `c` referencing every `some j`
exactly `k j` times; every rule has a terminal production. -/
abbrev fine : Skeleton (Option (Fin (r + 1))) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult
    | none, true, some j => if j = 0 then 1 else 0
    | some _, true, some j => k j
    | _, _, _ => 0
  cost
    | some _, true => c
    | _, _ => 0
  cost_nonneg R p := by rcases R with _ | _ <;> cases p <;> simp [hc]

/-- **The merge of the cycle onto one rule**: the start `none` references `some ()` once, and
`some ()` has a production of surcharge `c` referencing itself `∑ j, k j` times, `k j` the
multiplicities of the fine skeleton; each of the two rules also has a terminal production. -/
abbrev coarse : Skeleton (Option Unit) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult
    | none, true, some _ => 1
    | some _, true, some _ => ∑ j, k j
    | _, _, _ => 0
  cost
    | some _, true => c
    | _, _ => 0
  cost_nonneg R p := by rcases R with _ | _ <;> cases p <;> simp [hc]

/-- The fine and the coarse skeleton are both productive, through their terminal productions. -/
theorem productive : (fine k c hc).Productive ∧ (coarse k c hc).Productive :=
  ⟨fun R => .step (false : Bool) fun S h => by rcases R with _ | _ <;> exact absurd rfl h,
    fun R => .step (false : Bool) fun S h => by rcases R with _ | _ <;> exact absurd rfl h⟩

/-- The references of a production of the fine skeleton, summed over the rules with one image, are
those of the production of the coarse skeleton. -/
theorem sum_mult (R : Option (Fin (r + 1))) (p : Bool) (T : Option Unit) :
    ∑ S : {S : Option (Fin (r + 1)) // S.map (fun _ => ()) = T}, (fine k c hc).mult R p S.1 =
      (coarse k c hc).mult (R.map fun _ => ()) p T := by
  rcases T with _ | ⟨⟩
  · have h : ∀ S : {S : Option (Fin (r + 1)) // S.map (fun _ => ()) = none},
        (fine k c hc).mult R p S.1 = 0 := by
      rintro ⟨_ | j, hj⟩
      · rcases R with _ | _ <;> cases p <;> rfl
      · cases hj
    rw [Finset.sum_eq_zero fun S _ => h S]
    rcases R with _ | _ <;> cases p <;> rfl
  · let e : Fin (r + 1) ≃ {S : Option (Fin (r + 1)) // S.map (fun _ => ()) = some ()} :=
      { toFun := fun j => ⟨some j, rfl⟩
        invFun := fun S => S.1.getD 0
        left_inv := fun _ => rfl
        right_inv := fun ⟨S, hS⟩ => by
          rcases S with _ | j
          · cases hS
          · rfl }
    rw [← e.sum_comp]
    rcases R with _ | _ <;> cases p <;> simp [e]

/-- A rule other than the start reaches every such rule along references, when every `k j` is
positive. -/
theorem reachByStep_fine (hk : ∀ j, k j ≠ 0) (i j : Fin (r + 1)) :
    Condensation.ReachByStep (fine k c hc) (some i) (some j) :=
  Relation.TransGen.single ⟨(true : Bool), hk j⟩

/-- Nothing references the start, in either skeleton. -/
theorem not_reachByStep_none (R : Option (Fin (r + 1))) (R' : Option Unit) :
    ¬ Condensation.ReachByStep (fine k c hc) R none ∧
      ¬ Condensation.ReachByStep (coarse k c hc) R' none := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨T, -, p, hp⟩ := Relation.TransGen.tail'_iff.1 h
    exact hp (by rcases T with _ | _ <;> cases p <;> rfl)
  · obtain ⟨T, -, p, hp⟩ := Relation.TransGen.tail'_iff.1 h
    exact hp (by rcases T with _ | _ <;> cases p <;> rfl)

/-- **The cycle merges onto one rule without fusing components.** When every `k j` is positive,
there is a merge of the fine skeleton onto the coarse one that keeps the surcharges and fuses no
components, with the identity on productions. -/
theorem exists_merge (hk : ∀ j, k j ≠ 0) :
    ∃ μ : (fine k c hc).SkeletonMerge (coarse k c hc) none none, μ.FusesNoComponents ∧
      μ.vmap = Option.map (fun _ => ()) ∧ ∀ R p, HEq (μ.emap R p) p := by
  have ref : ∀ (R : Option (Fin (r + 1))) (p : Bool),
      ∃ σ : (Σ T : Option Unit, Fin ((coarse k c hc).mult (R.map fun _ => ()) p T)) ≃
          Σ S : Option (Fin (r + 1)), Fin ((fine k c hc).mult R p S),
        ∀ x, (σ x).1.map (fun _ => ()) = x.1 := by
    intro R p
    have e : ∀ T : Option Unit, Nonempty (Fin ((coarse k c hc).mult (R.map fun _ => ()) p T) ≃
        Σ S : {S : Option (Fin (r + 1)) // S.map (fun _ => ()) = T},
          Fin ((fine k c hc).mult R p S.1)) := fun T =>
      Fintype.card_eq.1 (by
        rw [Fintype.card_sigma, Fintype.card_fin]
        exact ((Finset.sum_congr rfl fun S _ => Fintype.card_fin _).trans
          (sum_mult k c hc R p T)).symm)
    refine ⟨((Equiv.sigmaCongrRight fun T => (e T).some).trans
      { toFun := fun x => ⟨x.2.1.1, x.2.2⟩
        invFun := fun y => ⟨y.1.map fun _ => (), ⟨⟨y.1, rfl⟩, y.2⟩⟩
        left_inv := ?_
        right_inv := fun _ => rfl }), fun x => ((e x.1).some x.2).1.2⟩
    rintro ⟨T, ⟨S, rfl⟩, i⟩
    rfl
  choose σ hσ using ref
  refine ⟨{ vmap := Option.map fun _ => ()
            emap := fun _ p => p
            ref := fun R p => σ R p
            ref_fst := fun R p x => hσ R p x
            vmap_surjective := fun T => by
              rcases T with _ | ⟨⟩
              exacts [⟨none, rfl⟩, ⟨some 0, rfl⟩]
            vmap_start := rfl
            start_fiber := fun R hR => by
              rcases R with _ | _
              · rfl
              · cases hR
            emap_bijective := fun _ => Function.bijective_id
            cost_eq := fun R p => by rcases R with _ | _ <;> cases p <;> rfl },
    fun R S => ?_, rfl, fun _ _ => HEq.rfl⟩
  change _ ↔ S.map (fun _ => ()) ∈ Condensation.component _ (R.map fun _ => ())
  rw [Condensation.mem_component_iff, Condensation.mem_component_iff]
  rcases R with _ | i <;> rcases S with _ | j
  · simp
  · simp [(not_reachByStep_none k c hc (some j) (some ())).1,
      (not_reachByStep_none k c hc (some j) (some ())).2]
  · simp [(not_reachByStep_none k c hc (some i) (some ())).1,
      (not_reachByStep_none k c hc (some i) (some ())).2]
  · exact ⟨fun _ => .inl rfl, fun _ =>
      .inr ⟨reachByStep_fine k c hc hk i j, reachByStep_fine k c hc hk j i⟩⟩

/-- The pattern of the production of surcharge `c` in the fine skeleton is the multiset of the `k
j`, when every `k j` is positive. -/
theorem pattern_fine (hk : ∀ j, k j ≠ 0) (i : Fin (r + 1)) :
    (fine k c hc).pattern (some i) (true : Bool) = Finset.univ.val.map k := by
  have : (Finset.univ.filter fun S => (fine k c hc).mult (some i) (true : Bool) S ≠ 0) =
      Finset.univ.map ⟨some, Option.some_injective _⟩ := by
    ext S
    rw [Finset.mem_filter]
    rcases S with _ | j
    · exact ⟨fun h => absurd rfl h.2, fun h => by simp at h⟩
    · exact ⟨fun _ => by simp, fun _ => ⟨Finset.mem_univ _, hk j⟩⟩
  unfold Skeleton.pattern
  rw [this, Finset.map_val, Multiset.map_map]
  rfl

/-- The pattern of the production of surcharge `c` in the coarse skeleton is the one number `∑ j, k
j`, when every `k j` is positive. -/
theorem pattern_coarse (hk : ∀ j, k j ≠ 0) :
    (coarse k c hc).pattern (some ()) (true : Bool) = {∑ j, k j} := by
  have h0 : ∑ j, k j ≠ 0 := fun h => hk 0 (Finset.sum_eq_zero_iff.1 h 0 (Finset.mem_univ _))
  have : (Finset.univ.filter fun S => (coarse k c hc).mult (some ()) (true : Bool) S ≠ 0) =
      {some ()} := by
    ext S
    rw [Finset.mem_filter]
    rcases S with _ | ⟨⟩
    · exact ⟨fun h => absurd rfl h.2, fun h => by simp at h⟩
    · exact ⟨fun _ => by simp, fun _ => ⟨Finset.mem_univ _, h0⟩⟩
  unfold Skeleton.pattern
  rw [this]
  rfl

end PatternCharge

/-- **A merge-invariant charge that reads the pattern of the references reads only their total.** If
the charge of a family is, on every skeleton, a function `ψ` of a production's surcharge and its
pattern, and the family is merge invariant, then it is a data family: one function of the surcharge
and the number of references gives its charge on every skeleton. -/
theorem UniformCostFamily.isDataFamily_of_isMergeInvariant_of_pattern (F : UniformCostFamily.{0})
    (ψ : ℝ → Multiset ℕ → ℝ)
    (hψ : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (R : V) (p : G.Production R),
      (F.family V).charge G R p = ψ (G.cost R p) (G.pattern R p))
    (hF : F.IsMergeInvariant) : F.IsDataFamily := by
  have key : ∀ (c : ℝ), 0 ≤ c → ∀ M : Multiset ℕ, 0 ∉ M → M ≠ 0 → ψ c M = ψ c {M.sum} := by
    intro c hc M h0 hM
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (mt Multiset.card_eq_zero.1 hM)
    obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = M := Quotient.exists_rep M
    have hl : l.length = r + 1 := hr
    let k : Fin (r + 1) → ℕ := fun i => l.get (i.cast hl.symm)
    have hkl : Finset.univ.val.map k = (l : Multiset ℕ) := by
      have h : List.ofFn k = l := by
        refine List.ext_get (by rw [List.length_ofFn, hl]) fun n h1 h2 => ?_
        rw [List.get_ofFn]
        rfl
      rw [← h, Fin.univ_val_map]
    have hk : ∀ j, k j ≠ 0 := fun j hj => h0 (by
      rw [← hkl]
      exact Multiset.mem_map.2 ⟨j, Finset.mem_univ_val j, hj⟩)
    have hs : ∑ j, k j = (l : Multiset ℕ).sum := by rw [← hkl]; rfl
    obtain ⟨μ, hμ, hv, he⟩ := PatternCharge.exists_merge k c hc hk
    have h := hF _ _ _ _ _ _ (PatternCharge.productive k c hc).1
      (PatternCharge.productive k c hc).2 μ hμ (some 0) (true : Bool)
    have he' : (F.family (Option Unit)).charge (PatternCharge.coarse k c hc) (some ())
        (true : Bool) =
          (F.family _).charge (PatternCharge.fine k c hc) (some 0) (true : Bool) := by
      rw [← h]
      have hvm : μ.vmap (some 0) = some () := by rw [hv]; rfl
      have := he (some 0) (true : Bool)
      generalize μ.emap (some 0) (true : Bool) = q at this ⊢
      generalize μ.vmap (some 0) = T at q this hvm ⊢
      subst hvm
      rw [eq_of_heq this]
    have hψ₁ := hψ _ (PatternCharge.coarse k c hc) (some ()) (true : Bool)
    have hψ₂ := hψ _ (PatternCharge.fine k c hc) (some 0) (true : Bool)
    rw [PatternCharge.pattern_coarse k c hc hk, hs] at hψ₁
    rw [PatternCharge.pattern_fine k c hc hk, hkl] at hψ₂
    exact hψ₂.symm.trans (he'.symm.trans hψ₁)
  refine ⟨fun c n => ψ c (if n = 0 then 0 else {n}), fun V _ _ G R p => ?_⟩
  rw [hψ, ← G.sum_pattern R p]
  by_cases hM : G.pattern R p = 0
  · simp [hM]
  · have hs : (G.pattern R p).sum ≠ 0 := fun h => by
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hM
      exact G.zero_notMem_pattern R p ((Multiset.sum_eq_zero_iff.1 h a ha) ▸ ha)
    refine Eq.trans ?_ (congrArg (ψ (G.cost R p)) (if_neg hs).symm)
    exact key _ (G.cost_nonneg R p) _ (G.zero_notMem_pattern R p) hM

end PricedGrammars
