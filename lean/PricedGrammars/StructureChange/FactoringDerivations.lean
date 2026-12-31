/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.StructureChange.BlockLift
public import PricedGrammars.StructureChange.Factoring
import PricedGrammars.StructureChange.FactoringRefCountCharge

/-!
# Factoring a production: admissibility, the derivations, and the accumulated charge along the tree
  map

Factoring a production `p` of a rule through a fresh rule (`Skeleton.Factoring`) keeps
every rule reachable, keeps the skeleton productive, and the tree map `embed` is a
bijection from the derivations of `G` onto those of the factored skeleton at every old rule, with
the tree map back `forget` as its inverse. The tree map replaces every node of `p` in a
derivation by two nodes: the factored production, holding the kept references and one reference to
the fresh rule, and the fresh production, holding the moved references. So each use of `p` gains
one node, and the accumulated charge of the image of a derivation is the accumulated charge of the
derivation plus, for every use of `p`, one constant: the charge of the factored production plus
the charge of the fresh production minus the charge of `p`.

## Main results

### Admissibility and the derivations

* `Factoring.graph_isPreconditioned` — the factored skeleton is preconditioned at `some s`
  when `G` is preconditioned at `s`.
* `Factoring.graph_isAdmissibleGrammar` — on an admissible grammar, the factored skeleton is
  preconditioned and productive, and every family on every type of rules holding the
  skeleton ticket charges it as an admissible grammar.
* `Factoring.forget_embed`, `Factoring.embed_forget` — the two tree maps are mutually
  inverse at every old rule; `Factoring.embed_bijective`.
* `Factoring.nodeCount_embed` — the node count of the image is the node count plus the number
  of uses of the factored production.
* `Factoring.prob_embed_liftProdFun` — the probability of `f.embed τ` under
  `f.liftProdFun P 1` is the probability of `τ` under `P`, for any rows `P`.

### The accumulated charge

* `Factoring.derivCharge_embed` — for a charge `γ'` of the factored skeleton agreeing with a
  charge `γ` of `G` at every production other than the factored one, the accumulated charge of
  `f.embed τ` under `γ'` is that of `τ` under `γ` plus the number of uses of `p` in `τ` times
  `γ'` at the factored production plus `γ'` at the fresh production minus `γ` at `p`.
* `Factoring.derivCharge_embed_dataCharge` — under a data-charge family (each skeleton charged
  by one function `φ` of a production's surcharge and reference count), each use of `p` changes the
  accumulated charge by `φ (c, k_kept + 1) + φ (0, k_moved) - φ (c, k)`, with `c` the surcharge of
  `p`, `k` its reference count and `k_kept`, `k_moved` the kept and moved reference totals.

## Modeling decisions

* The tree maps are `Factoring.embed` and `Factoring.forget`; at the fresh rule the
  inverse statement reads a derivation as the node of the fresh production over the images of the
  family `forget` returns.
* The charge of the factored skeleton is the family's charge on it; nothing is carried. That the
  fresh production carries zero surcharge is a lemma of the module that builds the factoring
  (`Factoring.graph_cost_none` of `Factoring`).
* The accumulated charge is `BlockLift.derivCharge`; the number of uses of `p` is
  `ResidualLedger.prodCount G f.prod`.
* The general charge identity takes arbitrary real charges on the two skeletons, tied only by
  agreement at the productions that are not factored; the data-charge identity reads the two charges
  off two cost families through the per-production charges of
  `Factoring.charge_old_of_not_isFactored`, `Factoring.charge_factored` and
  `Factoring.charge_none`. The step charge `1 + cost` is the data-charge instance `φ x k = 1 +
  x`, whose per-use constant is `1`; it is not restated.

## Scope

* Proved: the charge-free admissibility clauses, the ticket consequence, the bijection of
  derivations, the node count, the per-derivation identity of probabilities under the lifted rows
  (an identity of products, for any rows), and the two accumulated-charge identities.
* The charge identities hold at every rule, every derivation and every factoring, with no
  admissibility, positivity or subcriticality hypothesis: they are bookkeeping along the tree
  map. The sign of the per-use constant is not discussed (it depends on `φ`).
* Nothing here computes the pricing, the solved charges, the shares, the base or the law of the
  factored skeleton, nor the safety of the lifted rows.

## Tags

structure change, factoring, fresh rule, tree map, bijection, reachability, node count,
accumulated charge, data charge
-/

@[expose] public section
section FactoredDerivations

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Factoring

variable {V : Type*} [Fintype V] {G : Skeleton V} (f : G.Factoring)

/-! ### Surcharges -/

/-! ### Reachability -/

/-- In the factored skeleton the fresh rule is reachable from the old rule `some S` when the
factored rule is reachable from `S` in `G`. -/
theorem reach_graph_none {S : V} (hS : G.Reach S f.rule) : f.graph.Reach (some S) none :=
  CountFlow.UsedReaches.step (f.reach_graph_some hS) (f.oldProduction f.prod) trivial (by
    rw [f.graph_mult_factored_none]
    exact one_ne_zero)

/-- **The factored skeleton is preconditioned** at `some s` when `G` is preconditioned at `s`. -/
theorem graph_isPreconditioned {s : V} (h : G.IsPreconditioned s) :
    f.graph.IsPreconditioned (some s)
  | none => f.reach_graph_none (h f.rule)
  | some T => f.reach_graph_some (h T)

/-! ### Admissibility -/

/-- **The factored skeleton of an admissible grammar is admissible at every family with the skeleton
ticket**: it is preconditioned at `some s`, with `s` the start of the grammar, and productive, and
every family on every type of rules holding the skeleton ticket charges it as an admissible grammar.
-/
theorem graph_isAdmissibleGrammar {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (f : G.Factoring) :
    (f.graph.IsPreconditioned (some s) ∧ f.graph.Productive) ∧
    ∀ 𝓕 : UniformCostFamily.{0}, 𝓕.HasSkeletonTickets →
      f.graph.IsAdmissibleGrammar (some s) ((𝓕.family (Option V)).charge f.graph) :=
  ⟨⟨f.graph_isPreconditioned hadm.preconditioned,
      f.graph_productive hadm.productive⟩,
    fun _ h𝓕 => (h𝓕 (Option V)).isAdmissibleGrammar
      (f.graph_isPreconditioned hadm.preconditioned) (f.graph_productive hadm.productive)⟩

/-! ### The tree maps are inverse -/

/-- The tree map back at a node of an old rule, read reference by reference: it is the node of the
production `p` over the children `τch` when the old references read back to `τch` at the kept
references and, at the factored production, the node at the fresh rule reads back to `τch` at the
moved references. -/
theorem forget_node_some_eq {R : V} (p : G.Production R)
    (ch : ∀ S : Option V, Fin (f.graph.mult (some R) (f.oldProduction p) S) → f.graph.Derivation S)
    (τch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (hsome : ∀ S k, f.forget (ch (some S) k) = τch S (f.keptRef p S k))
    (hnone : ∀ (h : f.IsFactored R p) k S j,
      (f.forget (ch none k) : ∀ S : V, Fin (f.moved S) → G.Derivation S) S j =
        τch S (f.movedRef h S j)) :
    f.forget (.node (f.oldProduction p) ch : f.graph.Derivation (some R)) = .node p τch := by
  classical
  rw [forget]
  congr 1
  funext S j
  by_cases h : f.IsFactored R p
  · refine (dif_pos h).trans ?_
    by_cases hj : j.val < f.kept S
    · refine (dif_pos hj).trans ?_
      rw [hsome]
      rfl
    · refine (dif_neg hj).trans ?_
      rw [hnone h]
      congr 1
      ext
      simp only [movedRef_val]
      omega
  · refine (dif_neg h).trans ?_
    rw [hsome]
    rfl

/-- **Forgetting after the tree map is the identity**: `forget (embed τ) = τ` at every derivation
`τ` of `G`. -/
theorem forget_embed : ∀ {R : V} (τ : G.Derivation R), f.forget (f.embed τ) = τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    rw [embed]
    exact f.forget_node_some_eq p _ ch (fun S k => ih S _) (fun _ _ S j => ih S _)

/-- The tree map at a node, read reference by reference: the image of the node of a production `p`
over the children `τch` is the node of `p` over the children `ch` when the kept references map to
`ch` at the old references and, at the factored production, the reference to the fresh rule carries
a node of the fresh production over the images of the moved references. -/
theorem embed_node_eq {R : V} (p : G.Production R) (τch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (ch : ∀ S : Option V, Fin (f.graph.mult (some R) (f.oldProduction p) S) → f.graph.Derivation S)
    (hsome : ∀ S k, f.embed (τch S (f.keptRef p S k)) = ch (some S) k)
    (hnone : ∀ (h : f.IsFactored R p) k, ∃ chn, ch none k = .node f.freshProduction chn ∧
      ∀ S j, f.embed (τch S (f.movedRef h S j)) = chn (some S) j) :
    f.embed (.node p τch) = .node (f.oldProduction p) ch := by
  rw [embed]
  congr 1
  funext x k
  cases x with
  | none =>
    obtain ⟨chn, e, hc⟩ := hnone (f.isFactored_of_freshRef k) k
    rw [e]
    exact congrArg (Derivation.node f.freshProduction) (funext fun y => funext fun j => by
      cases y with
      | none => exact (Nat.not_lt_zero _ j.isLt).elim
      | some S => exact hc S j)
  | some S => exact hsome S k

/-- The two tree maps are inverse on the factored skeleton, stated at every rule: at an old rule
the tree map undoes the tree map back; a derivation at the fresh rule is the node of the fresh
production whose children are the images of the family it reads back to. -/
theorem embed_forget_gen : ∀ {x : Option V} (σ : f.graph.Derivation x),
    match x, σ with
    | some _, σ => f.embed (f.forget σ) = σ
    | none, σ => ∃ chn, σ = .node f.freshProduction chn ∧
        ∀ S j, f.embed ((f.forget σ : ∀ S : V, Fin (f.moved S) → G.Derivation S) S j) =
          chn (some S) j := by
  classical
  intro x σ
  induction σ with
  | @node x u ch ih =>
    cases x with
    | none =>
      obtain rfl := f.eq_freshProduction u
      exact ⟨ch, rfl, fun S j => (ih (some S) j : f.embed (f.forget (ch (some S) j)) = _)⟩
    | some R =>
      obtain ⟨u, rfl⟩ : ∃ p : G.Production R, f.oldProduction p = u := ⟨u, rfl⟩
      change f.embed (f.forget (.node (f.oldProduction u) ch)) = .node (f.oldProduction u) ch
      rw [forget]
      refine f.embed_node_eq u _ ch (fun S k => ?_) (fun h k => ?_)
      · have ihS := (ih (some S) k : f.embed (f.forget (ch (some S) k)) = ch (some S) k)
        by_cases h : f.IsFactored R u
        · refine (congrArg f.embed (dif_pos h)).trans ?_
          have hk : (f.keptRef u S k).val < f.kept S := by
            change k.val < f.kept S
            exact lt_of_lt_of_eq k.isLt (f.graph_mult_factored_of h S)
          exact (congrArg f.embed (dif_pos hk)).trans ihS
        · exact (congrArg f.embed (dif_neg h)).trans ihS
      · obtain ⟨chn, e, hc⟩ := ih none k
        refine ⟨chn, e, fun S j => ?_⟩
        have hk : (⟨0, lt_of_lt_of_eq Nat.one_pos (f.graph_mult_factored_none_of h).symm⟩ :
            Fin (f.graph.mult (some R) (f.oldProduction u) none)) = k := by
          ext
          have := lt_of_lt_of_eq k.isLt (f.graph_mult_factored_none_of h)
          change 0 = k.val
          omega
        have hj : ¬ (f.movedRef h S j).val < f.kept S := by
          change ¬ f.kept S + j.val < f.kept S
          omega
        refine (congrArg f.embed (dif_pos h)).trans ?_
        refine (congrArg f.embed (dif_neg hj)).trans ?_
        rw [hk, ← hc S j]
        congr 1
        exact congrArg _ (Fin.ext (by
          change f.kept S + j.val - f.kept S = j.val
          omega))

/-- **The tree map after forgetting is the identity** at every old rule. -/
theorem embed_forget {R : V} (σ : f.graph.Derivation (some R)) :
    f.embed (f.forget σ) = σ :=
  f.embed_forget_gen σ

/-- **The tree map is a bijection** from the derivations of `G` from `R` onto those of the
factored skeleton from `some R`. -/
theorem embed_bijective (R : V) : Function.Bijective (f.embed (R := R)) :=
  ⟨fun a b hab => by
      have h := congrArg f.forget hab
      rwa [forget_embed, forget_embed] at h,
    fun σ => ⟨f.forget σ, f.embed_forget σ⟩⟩

/-! ### The node count -/

open Classical in
/-- **One node per use of the factored production**: the tree map adds to a derivation exactly one
node, at the fresh rule, for every application of the factored production. -/
theorem nodeCount_embed : ∀ {R : V} (τ : G.Derivation R),
    DerivationLaw.nodeCount (f.embed τ) =
      DerivationLaw.nodeCount τ + ResidualLedger.prodCount G f.prod τ := by
  have sum_fin_eq_one : ∀ {n : ℕ} (φ : Fin n → ℕ) (c : ℕ), n = 1 → (∀ k, φ k = c) →
      ∑ k, φ k = c := by
    intro n φ c hn hφ
    subst hn
    rw [Fin.sum_univ_one, hφ]
  have sum_fin_eq_zero : ∀ {n : ℕ} (φ : Fin n → ℕ), n = 0 → ∑ k, φ k = 0 := by
    intro n φ hn
    subst hn
    rfl
  intro R τ
  induction τ with
  | @node R p ch ih =>
    -- the summand of the right side, read on values at the references
    let F : ∀ S, Fin (G.mult R p S) → ℕ := fun S i =>
      DerivationLaw.nodeCount (ch S i) + ResidualLedger.prodCount G f.prod (ch S i)
    let g : V → ℕ → ℕ := fun S v => if hv : v < G.mult R p S then F S ⟨v, hv⟩ else 0
    have hA : ∀ S, ∑ i, F S i = ∑ v ∈ Finset.range (G.mult R p S), g S v := fun S => by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp only [g, dif_pos i.isLt]
    have hB : ∀ S, ∑ k : Fin (f.graph.mult (some R) (f.oldProduction p) (some S)),
        DerivationLaw.nodeCount (f.embed (ch S (f.keptRef p S k))) =
          ∑ v ∈ Finset.range (f.graph.mult (some R) (f.oldProduction p) (some S)), g S v := fun S
              => by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih]
      simp only [g, F, dif_pos (lt_of_lt_of_le k.isLt (f.graph_mult_some_some_le R p S))]
      rfl
    have hR : DerivationLaw.nodeCount (Derivation.node p ch) +
        ResidualLedger.prodCount G f.prod (Derivation.node p ch) =
          (1 + if f.IsFactored R p then 1 else 0) + ∑ S, ∑ i, F S i := by
      rw [DerivationLaw.nodeCount_node_sum, ResidualLedger.prodCount, Fintype.sum_sigma]
      simp only [F, Finset.sum_add_distrib, isFactored_iff]
      ring
    rw [hR, embed, DerivationLaw.nodeCount_node_sum, Fintype.sum_option]
    by_cases h : f.IsFactored R p
    · have hC : ∀ S, ∑ j : Fin (f.moved S),
          DerivationLaw.nodeCount (f.embed (ch S (f.movedRef h S j))) =
            ∑ v ∈ Finset.range (f.moved S), g S (f.kept S + v) := fun S => by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih]
        have hv : f.kept S + j.val < G.mult R p S := (f.movedRef h S j).isLt
        simp only [g, F, dif_pos hv]
        rfl
      rw [if_pos h, sum_fin_eq_one _ (1 + ∑ S, ∑ v ∈ Finset.range (f.moved S), g S (f.kept S + v))
        (f.graph_mult_factored_none_of h) fun k => ?_]
      · simp only [hB, f.graph_mult_factored_of h]
        have hsplit : ∀ S, ∑ v ∈ Finset.range (f.kept S), g S v +
            ∑ v ∈ Finset.range (f.moved S), g S (f.kept S + v) = ∑ i, F S i := fun S => by
          rw [hA, ← Finset.sum_range_add, f.kept_add_moved S, f.mult_eq_of_isFactored h S]
        rw [← Finset.sum_congr rfl fun S _ => hsplit S, Finset.sum_add_distrib]
        ring
      · rw [DerivationLaw.nodeCount_node_sum, Fintype.sum_option,
          sum_fin_eq_zero _ (f.graph_mult_none_none _), zero_add]
        exact congrArg (1 + ·) (Finset.sum_congr rfl fun S _ => hC S)
    · rw [if_neg h, sum_fin_eq_zero _ (f.graph_mult_some_none_of_not h), zero_add]
      simp only [hB, f.graph_mult_some_some_of_not h, ← hA]

/-- **Factoring keeps every derivation's probability**: under the old rows lifted with probability
one at the fresh rule, the image of a derivation along the factoring's tree map has the
derivation's probability. -/
theorem prob_embed_liftProdFun (P : G.ProdFun) :
    ∀ {R : V} (τ : G.Derivation R), (f.embed τ).prob (f.liftProdFun P 1) = τ.prob P := by
  have prod_fin_eq_one : ∀ {n : ℕ} (φ : Fin n → ℝ) (c : ℝ), n = 1 → (∀ k, φ k = c) →
      ∏ k, φ k = c := by
    intro n φ c hn hφ
    subst hn
    rw [Fin.prod_univ_one, hφ]
  have prod_fin_eq_zero : ∀ {n : ℕ} (φ : Fin n → ℝ), n = 0 → ∏ k, φ k = 1 := by
    intro n φ hn
    subst hn
    rfl
  intro R τ
  induction τ with
  | @node R p ch ih =>
    classical
    let F : ∀ S, Fin (G.mult R p S) → ℝ := fun S i => (ch S i).prob P
    let g : V → ℕ → ℝ := fun S v => if hv : v < G.mult R p S then F S ⟨v, hv⟩ else 1
    have hA : ∀ S, ∏ i, F S i = ∏ v ∈ Finset.range (G.mult R p S), g S v := fun S => by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => by simp only [g, dif_pos i.isLt]
    have hB : ∀ S, ∏ k : Fin (f.graph.mult (some R) (f.oldProduction p) (some S)),
        (f.embed (ch S (f.keptRef p S k))).prob (f.liftProdFun P 1) =
          ∏ v ∈ Finset.range (f.graph.mult (some R) (f.oldProduction p) (some S)), g S v := fun S
              => by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [ih]
      simp only [g, F, dif_pos (lt_of_lt_of_le k.isLt (f.graph_mult_some_some_le R p S))]
      rfl
    have hR : (Derivation.node p ch).prob P = P R p * ∏ S, ∏ i, F S i := by
      rw [Derivation.prob_node, Fintype.prod_sigma]
    rw [hR, embed, Derivation.prob_node, Fintype.prod_sigma, Fintype.prod_option]
    by_cases h : f.IsFactored R p
    · have hC : ∀ S, ∏ j : Fin (f.moved S),
          (f.embed (ch S (f.movedRef h S j))).prob (f.liftProdFun P 1) =
            ∏ v ∈ Finset.range (f.moved S), g S (f.kept S + v) := fun S => by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [ih]
        have hv : f.kept S + j.val < G.mult R p S := (f.movedRef h S j).isLt
        simp only [g, F, dif_pos hv]
        rfl
      rw [prod_fin_eq_one _ (∏ S, ∏ v ∈ Finset.range (f.moved S), g S (f.kept S + v))
        (f.graph_mult_factored_none_of h) fun k => ?_]
      · simp only [hB, f.graph_mult_factored_of h]
        have hsplit : ∀ S, (∏ v ∈ Finset.range (f.kept S), g S v) *
            ∏ v ∈ Finset.range (f.moved S), g S (f.kept S + v) = ∏ i, F S i := fun S => by
          rw [hA, ← Finset.prod_range_add, f.kept_add_moved S, f.mult_eq_of_isFactored h S]
        rw [← Finset.prod_congr rfl fun S _ => hsplit S, Finset.prod_mul_distrib]
        change P R p * _ = _
        ring
      · rw [Derivation.prob_node, Fintype.prod_sigma, Fintype.prod_option,
          prod_fin_eq_zero _ (f.graph_mult_none_none _), one_mul]
        change 1 * _ = _
        rw [one_mul]
        exact Finset.prod_congr rfl fun S _ => hC S
    · rw [prod_fin_eq_zero _ (f.graph_mult_some_none_of_not h), one_mul]
      simp only [hB, f.graph_mult_some_some_of_not h, ← hA]
      rfl

end Factoring

end Skeleton

end PricedGrammars

end FactoredDerivations

section FactoredWalkCharge

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Factoring

variable {V : Type*} [Fintype V] {G : Skeleton V} (f : G.Factoring)

open Classical in
/-- **The accumulated charge along the tree map**: for a charge `γ'` of the factored skeleton
agreeing with a charge `γ` of `G` at every production that is not the factored one, the image of
a derivation accumulates the derivation's charge plus, per use of the factored production, the
charges of the factored and the fresh productions minus the charge of the factored production
in `G`. -/
theorem derivCharge_embed (γ' : f.graph.ProdFun) (γ : G.ProdFun)
    (hγ : ∀ (R : V) (p : G.Production R), ¬ f.IsFactored R p → γ' (some R) (f.oldProduction p) = γ R
        p) :
    ∀ {R : V} (τ : G.Derivation R),
      BlockLift.derivCharge γ' (f.embed τ) =
        BlockLift.derivCharge γ τ + (ResidualLedger.prodCount G f.prod τ : ℝ) *
          (γ' (some f.rule) (f.oldProduction f.prod) + γ' none f.freshProduction - γ f.rule f.prod)
              := by
  set D := γ' (some f.rule) (f.oldProduction f.prod) + γ' none f.freshProduction - γ f.rule f.prod
      with hD
  have sum_fin_eq_one : ∀ {n : ℕ} (ψ : Fin n → ℝ) (c : ℝ), n = 1 → (∀ k, ψ k = c) →
      ∑ k, ψ k = c := by
    intro n ψ c hn hψ
    subst hn
    rw [Fin.sum_univ_one, hψ]
  have sum_fin_eq_zero : ∀ {n : ℕ} (ψ : Fin n → ℝ), n = 0 → ∑ k, ψ k = 0 := by
    intro n ψ hn
    subst hn
    rfl
  intro R τ
  induction τ with
  | @node R p ch ih =>
    let F : ∀ S, Fin (G.mult R p S) → ℝ := fun S i =>
      BlockLift.derivCharge γ (ch S i) + (ResidualLedger.prodCount G f.prod (ch S i) : ℝ) * D
    let g : V → ℕ → ℝ := fun S v => if hv : v < G.mult R p S then F S ⟨v, hv⟩ else 0
    have hA : ∀ S, ∑ i, F S i = ∑ v ∈ Finset.range (G.mult R p S), g S v := fun S => by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp only [g, dif_pos i.isLt]
    have hB : ∀ S, ∑ k : Fin (f.graph.mult (some R) (f.oldProduction p) (some S)),
        BlockLift.derivCharge γ' (f.embed (ch S (f.keptRef p S k))) =
          ∑ v ∈ Finset.range (f.graph.mult (some R) (f.oldProduction p) (some S)), g S v := fun S
              => by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih]
      simp only [g, F, dif_pos (lt_of_lt_of_le k.isLt (f.graph_mult_some_some_le R p S))]
      rfl
    have hR : BlockLift.derivCharge γ (Derivation.node p ch) +
        (ResidualLedger.prodCount G f.prod (Derivation.node p ch) : ℝ) * D =
          (γ R p + if f.IsFactored R p then D else 0) + ∑ S, ∑ i, F S i := by
      rw [BlockLift.derivCharge_node, ResidualLedger.prodCount, Fintype.sum_sigma]
      simp only [F, Finset.sum_add_distrib, isFactored_iff, Nat.cast_add, Nat.cast_sum,
        Finset.sum_mul, add_mul]
      split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] <;> ring
    rw [hR, embed, BlockLift.derivCharge_node, Fintype.sum_option]
    by_cases h : f.IsFactored R p
    · have hC : ∀ S, ∑ j : Fin (f.moved S),
          BlockLift.derivCharge γ' (f.embed (ch S (f.movedRef h S j))) =
            ∑ v ∈ Finset.range (f.moved S), g S (f.kept S + v) := fun S => by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih]
        have hv : f.kept S + j.val < G.mult R p S := (f.movedRef h S j).isLt
        simp only [g, F, dif_pos hv]
        rfl
      have hcharge : γ' (some R) (f.oldProduction p) + γ' none f.freshProduction = γ R p + D := by
        have := congrArg (fun e : Σ R, G.Production R =>
          γ' (some e.1) (f.oldProduction e.2) - γ e.1 e.2) ((f.isFactored_iff R p).1 h)
        simp only at this
        rw [hD]
        linarith
      rw [if_pos h, sum_fin_eq_one _ (γ' none f.freshProduction +
          ∑ S, ∑ v ∈ Finset.range (f.moved S), g S (f.kept S + v))
        (f.graph_mult_factored_none_of h) fun k => ?_]
      · simp only [hB, f.graph_mult_factored_of h]
        have hsplit : ∀ S, ∑ v ∈ Finset.range (f.kept S), g S v +
            ∑ v ∈ Finset.range (f.moved S), g S (f.kept S + v) = ∑ i, F S i := fun S => by
          rw [hA, ← Finset.sum_range_add, f.kept_add_moved S, f.mult_eq_of_isFactored h S]
        rw [← Finset.sum_congr rfl fun S _ => hsplit S, Finset.sum_add_distrib]
        linarith
      · rw [BlockLift.derivCharge_node, Fintype.sum_option,
          sum_fin_eq_zero _ (f.graph_mult_none_none _), zero_add]
        exact congrArg (γ' none f.freshProduction + ·) (Finset.sum_congr rfl fun S _ => hC S)
    · rw [if_neg h, sum_fin_eq_zero _ (f.graph_mult_some_none_of_not h), zero_add, add_zero,
        hγ R p h]
      simp only [hB, f.graph_mult_some_some_of_not h, ← hA]

/-- **The per-use constant of a factoring under a data-charge family**: when both cost families
charge every skeleton by one `φ` of a production's surcharge and reference count, every use of the
factored production `p` changes the accumulated charge by `φ (c, k_kept + 1) + φ (0, k_moved) -
φ (c, k)`, with `c` the surcharge of `p`, `k` its reference count and `k_kept`, `k_moved` the totals
of the kept and the moved references. -/
theorem derivCharge_embed_dataCharge (F : CostFamily (Option V)) (F₀ : CostFamily V)
    (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (hF₀ : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F₀.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    ∀ (R : V) (τ : G.Derivation R),
      BlockLift.derivCharge (F.charge f.graph) (f.embed τ) =
        BlockLift.derivCharge (F₀.charge G) τ +
          (ResidualLedger.prodCount G f.prod τ : ℝ) *
            (φ (G.cost f.rule f.prod) (1 + ∑ S, f.kept S) + φ 0 (∑ S, f.moved S) -
              φ (G.cost f.rule f.prod) (∑ S, G.mult f.rule f.prod S)) := by
  have h₁ := f.charge_old_of_not_isFactored F F₀ φ hF hF₀
  have h₂ := f.charge_factored F φ hF
  have h₃ := f.charge_none F φ hF
  intro R τ
  rw [f.derivCharge_embed (F.charge f.graph) (F₀.charge G) h₁ τ, h₂, h₃, hF₀]

end Factoring

end Skeleton

end PricedGrammars

end FactoredWalkCharge
