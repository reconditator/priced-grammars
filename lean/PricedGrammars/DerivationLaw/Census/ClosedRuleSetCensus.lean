/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.DerivationLaw.Census.StratumRecursion

/-!
# The census of a set of rules closed under references

A set of rules is closed under references when no production of its rules references a rule outside
it. A derivation from a rule of the set then uses rules of the set only, so its census and its
pressure are those of the set read as a skeleton of its own. This is how a formula proved for a
whole skeleton is carried to a closed set of rules inside a larger one.

The set is given by an injective map `f : W → V` naming its rules, so that a single rule is the
case `W = Unit` and a finite set of rules the case of its inclusion.

## Main definitions

* `Skeleton.comapRules` — the skeleton read on the rules `f w`: their productions, with the
  references to the other rules dropped.

## Main results

* `Skeleton.strataSum_comapRules` — the stratum sums from a rule of a closed set are those of the
  set on its own, at every size and every real order.
* `Skeleton.pressure_comapRules`, `Skeleton.realPressure_comapRules` — so is the pressure.
* `Skeleton.productive_comapRules` — the rules read out of a productive skeleton form a productive
  skeleton.
* `Skeleton.reachByStep_comapRules` — in a closed set, a rule reaching another in the skeleton
  reaches it inside the set.

## Modeling decisions

* **A map, not a subset.** `f` is injective rather than an inclusion, so that one rule can be read
  over `Unit` and no transport along a subtype is needed there.
* **Closedness is a hypothesis of the theorems, not of the definition.** `comapRules` is defined for
  every map; where the set is not closed it drops references, and nothing is claimed about it.
* **The table is any nonnegative table on the productions**; it need not be proper.

## Scope

Finitely many rules. Only the stratum sums, the pressure, productivity and reaching are carried;
nothing is stated about the solved charges or the pricing output of the smaller skeleton.

## Tags

skeleton, census, stratum sum, pressure, closed set of rules, reference graph
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V W : Type*} [Fintype V] [Fintype W]

/-- **The skeleton read on the rules `f w`**: each keeps its productions and their costs, and the
references to rules that `f` does not name are dropped. -/
@[reducible] def comapRules (G : Skeleton V) (f : W → V) : Skeleton W where
  Production w := G.Production (f w)
  eFin w := G.eFin (f w)
  nonempty w := G.nonempty (f w)
  mult w p w' := G.mult (f w) p (f w')
  cost w p := G.cost (f w) p
  cost_nonneg w p := G.cost_nonneg (f w) p

/-- **A closed set of rules has the census it has on its own**: where every reference of the rules
`f w` is to a rule `f w'`, the stratum sums from `f w` are those of the skeleton read on the set, at
every size `n` and every real order `β`. Here `f` is injective and `Q` is nonnegative. -/
theorem strataSum_comapRules {G : Skeleton V} {f : W → V} (hf : Function.Injective f)
    (hcl : ∀ w (p : G.Production (f w)) T, G.mult (f w) p T ≠ 0 → ∃ w', f w' = T)
    {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (β : ℝ) (n : ℕ) :
    ∀ w, G.strataSum Q (f w) n β = (G.comapRules f).strataSum (fun w p => Q (f w) p) w n β := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    rw [G.strataSum_zero, (G.comapRules f).strataSum_zero]
  · rw [SelfLoopCensus.strataSum_root_split Q hQ β hn,
      SelfLoopCensus.strataSum_root_split (G := G.comapRules f) (fun w p => Q (f w) p)
        (fun w p => hQ (f w) p) β hn]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    -- the reference occurrences of `p` in the two skeletons are the same
    let φ : (Σ w', Fin ((G.comapRules f).mult w p w')) → Σ T, Fin (G.mult (f w) p T) :=
      fun i => ⟨f i.1, i.2⟩
    have hφ : Function.Bijective φ := by
      constructor
      · rintro ⟨a, i⟩ ⟨b, j⟩ h
        simp only [φ, Sigma.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain rfl := hf h1
        rw [eq_of_heq h2]
      · rintro ⟨T, i⟩
        obtain ⟨w', rfl⟩ := hcl w p T (by have := i.2; omega)
        exact ⟨⟨w', i⟩, rfl⟩
    let e := Equiv.ofBijective φ hφ
    let E : {g : (Σ T, Fin (G.mult (f w) p T)) → ℕ // ∑ i, g i = n - 1} ≃
        {g : (Σ w', Fin ((G.comapRules f).mult w p w')) → ℕ // ∑ i, g i = n - 1} :=
      (Equiv.arrowCongr e.symm (Equiv.refl ℕ)).subtypeEquiv fun g => by
        have : ∑ i, (Equiv.arrowCongr e.symm (Equiv.refl ℕ)) g i = ∑ i, g i := e.sum_comp g
        rw [this]
    rw [← E.tsum_eq]
    refine tsum_congr fun g => ?_
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine ih _ ?_ i.1
    have h1 := Finset.single_le_sum (f := fun j => g.1 j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (e i))
    have h2 := g.2
    change g.1 (e i) < n
    simp only at h1
    omega

/-- **The pressure from a rule of a closed set** is that of the set read on its own, at every real
order. Here the map `f` that names the rules of the set is injective and `Q` is nonnegative. -/
theorem pressure_comapRules {G : Skeleton V} {f : W → V} (hf : Function.Injective f)
    (hcl : ∀ w (p : G.Production (f w)) T, G.mult (f w) p T ≠ 0 → ∃ w', f w' = T)
    {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (w : W) (β : ℝ) :
    G.pressure Q (f w) β = (G.comapRules f).pressure (fun w p => Q (f w) p) w β := by
  rw [G.pressure_eq, (G.comapRules f).pressure_eq]
  congr 1
  funext n
  exact strataSum_comapRules hf hcl hQ β n w

/-- The real-valued pressure from a rule of a closed set is that of the set read on its own. Here
the map `f` that names the rules of the set is injective and `Q` is nonnegative. -/
theorem realPressure_comapRules {G : Skeleton V} {f : W → V} (hf : Function.Injective f)
    (hcl : ∀ w (p : G.Production (f w)) T, G.mult (f w) p T ≠ 0 → ∃ w', f w' = T)
    {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (w : W) :
    G.realPressure Q (f w) = (G.comapRules f).realPressure (fun w p => Q (f w) p) w :=
  funext fun β => congrArg EReal.toReal (pressure_comapRules hf hcl hQ w β)

/-- The rules read out of a productive skeleton form a productive skeleton: a production with fewer
references is no harder to finish. -/
theorem productive_comapRules {G : Skeleton V} (f : W → V) (hprod : G.Productive) :
    (G.comapRules f).Productive := by
  have key : ∀ R, G.IsProductive R → ∀ w, f w = R → (G.comapRules f).IsProductive w := by
    intro R hR
    induction hR with
    | step p _ ih =>
      rintro w rfl
      exact IsProductive.step (G := G.comapRules f) p fun w' hw' => ih (f w') hw' w' rfl
  exact fun w => key (f w) (hprod (f w)) w rfl

/-- **Reaching inside a closed set**: if the rules `f w` are closed under references and `f w`
reaches `f w'` in one or more steps, then `w` reaches `w'` in the skeleton read on the set. Here `f`
is injective. -/
theorem reachByStep_comapRules {G : Skeleton V} {f : W → V} (hf : Function.Injective f)
    (hcl : ∀ w (p : G.Production (f w)) T, G.mult (f w) p T ≠ 0 → ∃ w', f w' = T) {w w' : W}
    (h : Condensation.ReachByStep G (f w) (f w')) :
    Condensation.ReachByStep (G.comapRules f) w w' := by
  have key : ∀ T, Condensation.ReachByStep G (f w) T →
      ∃ t, f t = T ∧ Condensation.ReachByStep (G.comapRules f) w t := by
    intro T hT
    induction hT with
    | single hR =>
      obtain ⟨p, hp⟩ := hR
      obtain ⟨t, rfl⟩ := hcl w p _ hp
      exact ⟨t, rfl, Relation.TransGen.single ⟨p, hp⟩⟩
    | tail _ hR ih =>
      obtain ⟨t, rfl, ht⟩ := ih
      obtain ⟨p, hp⟩ := hR
      obtain ⟨t', rfl⟩ := hcl t p _ hp
      exact ⟨t', rfl, ht.tail ⟨p, hp⟩⟩
  obtain ⟨t, ht, h1⟩ := key _ h
  rwa [← hf ht]

end Skeleton

end PricedGrammars
