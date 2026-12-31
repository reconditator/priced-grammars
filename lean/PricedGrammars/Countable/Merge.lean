/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.PricingLumping
public import PricedGrammars.StructureChange.Merge
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound

/-!
# Bisimulation merges of countable skeletons

A *bisimulation merge* of a countable skeleton `G` with start `s` onto a countable skeleton `G'`
is a surjective rule map `π` under which only `s` goes to `π s`, together with, at every rule `R`,
a bijection `f R` of the productions of `R` onto those of `π R` sending each production to one
whose reference multiset is the image of its reference multiset: the class counts `c_p ∘ π⁻¹`. A
charge is *pulled back* along the merge when `γ(p) = γ'(f p)`, and shares are *share-consistent*
when `m_p = m'_{f p}`.

Along a merge the pricing of `G` is the pricing of `G'` read through `π`: the charged operator, the
rule floors, the least fixed point `Γ̄_m = Γ̄_{m'} ∘ π`, the pricing outputs and the mean matrices
at class-constant vectors, the harmonic parts, exactness, the stages of productive rules and the
productive depth. Onto a finite skeleton at a positive charge, on a productive `G`, every
share-consistent share profile is exact and bounded, and a share-consistent share profile whose
chart is a law pulled back from `G'` is the pullback of the exact read-off of that law on `G'`.

## Main definitions

* `CountableSkeleton.IsBisimulationMerge G G' s π f` — `(π, f)` is a bisimulation merge.

## Main results

* `CountableSkeleton.IsBisimulationMerge.isPricingLumpingOf` — a pulled-back charge and
  share-consistent shares lump onto the pricing of `G'`; `.isLumpingOf` — a pulled-back row
  function lumps onto its row function on `G'`.
* `CountableSkeleton.IsBisimulationMerge.pricingOutput_comp`,
  `CountableSkeleton.IsBisimulationMerge.chart_comp` — the pricing output at a class-constant
  vector and the chart are pulled back production by production.
* `CountableSkeleton.IsBisimulationMerge.tsum_div_eq` — each rule's harmonic sum is its image's;
  `.hasPositiveRuleFloor_iff`.
* `Finsupp.mapDomain_apply_ne_zero_of_ne_zero` — a rule of a reference multiset has a positive count
  in the image reference multiset.
* `CountableSkeleton.IsBisimulationMerge.mem_prodStage_iff`, `.depth_eq`, `.productive_iff` —
  stages, productive depth and productivity are read through `π`.
* `CountableSkeleton.IsBisimulationMerge.isShareProfile_iff`, `.hasChargeFloor_iff`.
* `CountableSkeleton.IsPositiveCharge.hasChargeFloor_of_finite` — on a skeleton with finitely
  many rules and finitely many productions at every rule a positive charge has a floor.
* `CountableSkeleton.IsBisimulationMerge.isExactProfile_of_hasChargeFloor` — onto finitely many
  rules under a floor of the charge of `G'`, at a share profile: exact.
* `CountableSkeleton.IsBisimulationMerge.mem_boundedChargeProfiles` — the same on a productive `G`:
  bounded.
* `CountableSkeleton.IsBisimulationMerge.pricing_of_finite` — onto a finite skeleton at a positive
  charge, on a productive `G` at a share-consistent share profile: the charged operator commutes
  with the merge, (RF) holds with each rule's harmonic sum its image's, `Γ̄ = Γ̄' ∘ π` with no
  floor, the mean matrices lump, the profile is exact and bounded.
* `CountableSkeleton.IsBisimulationMerge.eq_chartInv_of_chart_eq` — onto a finite skeleton at a
  positive charge, on a productive `G`, a share-consistent share profile whose chart is `Q' ∘ f` is
  the pullback of the exact read-off of `Q'`.
* `Merge.mult_eq_sum`, `Merge.IsBisimulation.isBisimulationMerge` — a bisimulation merge of finite
  skeletons is a bisimulation merge of their countable skeletons.

## Modeling decisions

* **The merge is data plus a predicate.** The rule map `π` and the production maps `f` are given;
  `IsBisimulationMerge` asks that they form a merge. Reference bijections are not modelled: a
  production's references are a finitely supported multiset of rules, and "a reference bijection
  respecting `π`" is the equality of the image reference multiset with the class counts.
* **Data is a charge.** A countable skeleton carries no production data; the charge (or any row
  function) pulled back along `f` plays the role of the kept data.
* **Finite skeleton.** "Onto a finite skeleton" is `[Finite W]` with `G'.HasFiniteProductions`;
  where only a floor of the charge of `G'` is used, finitely many productions at every rule is not
  assumed.

## Scope

Productivity of `G` is a hypothesis of
`CountableSkeleton.IsBisimulationMerge.mem_boundedChargeProfiles`,
`CountableSkeleton.IsBisimulationMerge.pricing_of_finite` and
`CountableSkeleton.IsBisimulationMerge.eq_chartInv_of_chart_eq`. Boundedness needs it
(`CountableSkeleton.ProductiveSkeletonNeededWitness.loop_not_mem_boundedChargeProfiles`); the one
profile per pulled-back law does not
(`CountableSkeleton.IsBisimulationMerge.eq_chartInv_of_chart_eq_of_finite`). Nothing is said about
merges whose production maps are not bijections, nor about the existence of a merge; the coarsest
merge is in `PricedGrammars/Countable/CoarsestMerge.lean`.

## Tags

bisimulation, merge, lumping, quotient, pricing, exact profile, share-consistent
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace Finsupp

/-- An element of the support of a multiset gives its image a positive count. -/
theorem mapDomain_apply_ne_zero_of_ne_zero {V W : Type*} {π : V → W} {c : V →₀ ℕ} {S : V}
    (hS : c S ≠ 0) :
    c.mapDomain π (π S) ≠ 0 := by
  classical
  rw [Finsupp.mapDomain_apply_eq_sum]
  refine Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero hS) ?_)
  exact Finset.single_le_sum (f := fun i => c i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hS, rfl⟩)

end Finsupp

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*}

/-- **A bisimulation merge** `(π, f)` of `G` with start `s` onto `G'`: the rule map is onto, only
the start goes to the start's image, every production map is a bijection, and every production
is sent to one whose reference multiset is the image of its reference multiset under `π`. -/
structure IsBisimulationMerge (G : CountableSkeleton V) (G' : CountableSkeleton W) (s : V)
    (π : V → W) (f : ∀ R, G.Production R → G'.Production (π R)) : Prop where
  /-- Every rule of `G'` is the image of a rule of `G`. -/
  surjective : Function.Surjective π
  /-- Only the start goes to the start's image. -/
  start_fiber : ∀ R, π R = π s → R = s
  /-- The production maps are bijections. -/
  bijective : ∀ R, Function.Bijective (f R)
  /-- The reference multiset of the image production is the image of its reference multiset. -/
  mult_eq : ∀ R p, G'.mult (π R) (f R p) = (G.mult R p).mapDomain π

namespace IsBisimulationMerge

variable {G : CountableSkeleton V} {G' : CountableSkeleton W} {s : V} {π : V → W}
  {f : ∀ R, G.Production R → G'.Production (π R)}

/-- A sum over the productions of `R` of a function of the image production is the sum over the
productions of `π R`. Here `(π, f)` is a bisimulation merge of `G` with start `s` onto `G'`. -/
theorem tsum_comp_eq (h : G.IsBisimulationMerge G' s π f) (R : V)
    (g : G'.Production (π R) → ℝ≥0∞) : ∑' p, g (f R p) = ∑' p', g p' :=
  (Equiv.ofBijective _ (h.bijective R)).tsum_eq g

open Classical in
/-- **The pricing lumps along a merge**: a pulled-back charge with share-consistent shares lumps
onto the pricing of `G'`. -/
theorem isPricingLumpingOf (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p)) :
    G.IsPricingLumpingOf G' π γ m γ' m' := by
  intro R x
  simp_rw [hγ, hm, ← h.mult_eq]
  exact h.tsum_comp_eq R fun p' => if (γ' (π R) p', G'.mult (π R) p') = x then m' (π R) p' else 0

open Classical in
/-- **A pulled-back row function lumps** onto its row function on `G'`. Here `(π, f)` is a
bisimulation merge of `G` with start `s` onto `G'`. -/
theorem isLumpingOf (h : G.IsBisimulationMerge G' s π f) {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ a, G'.Production a → ℝ≥0∞} (hQ : ∀ R p, Q R p = Q' (π R) (f R p)) :
    G.IsLumpingOf G' π Q Q' := by
  intro R c
  simp_rw [hQ, ← h.mult_eq]
  exact h.tsum_comp_eq R fun p' => if G'.mult (π R) p' = c then Q' (π R) p' else 0

/-- The production charge at a class-constant vector is that through its image. Here `(π, f)` is a
bisimulation merge of `G` with start `s` onto `G'`, and `γ` is pulled back from `γ'`. -/
theorem prodCharge_comp (h : G.IsBisimulationMerge G' s π f) {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ a, G'.Production a → ℝ≥0} (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (x : W → ℝ≥0∞)
    {R : V} (p : G.Production R) : G.prodCharge γ (x ∘ π) p = G'.prodCharge γ' x (f R p) := by
  rw [CountableSkeleton.prodCharge_comp, hγ, prodCharge_eq_tsum, h.mult_eq]

/-- **The pricing output is pulled back** production by production at a class-constant vector. Here
`(π, f)` is a bisimulation merge of `G` with start `s` onto `G'`, `γ` is pulled back from `γ'` and
`m` is share-consistent with `m'`. -/
theorem pricingOutput_comp (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p))
    (x : W → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.pricingOutput γ m (x ∘ π) R p = G'.pricingOutput γ' m' x (π R) (f R p) := by
  rw [pricingOutput_apply, pricingOutput_apply, h.prodCharge_comp hγ, hm, Function.comp_apply]

/-- **The chart is pulled back**: the law priced by share-consistent shares at a pulled-back charge
is the pullback of the law priced on `G'`. Here `(π, f)` is a bisimulation merge of `G` with start
`s` onto `G'`. -/
theorem chart_comp (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p))
    (R : V) (p : G.Production R) : G.chart γ m R p = G'.chart γ' m' (π R) (f R p) := by
  rw [chart_apply, chart_apply, (h.isPricingLumpingOf hγ hm).chargedLfp_eq_comp,
    h.pricingOutput_comp hγ hm]

/-- **Each rule's harmonic sum is its image's**: `Σ_p m_p/γ(p) = Σ_{p'} m'_{p'}/γ'(p')`. Here
`(π, f)` is a bisimulation merge of `G` with start `s` onto `G'`, `γ` is pulled back from `γ'` and
`m` is share-consistent with `m'`. -/
theorem tsum_div_eq (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p)) (R : V) :
    ∑' p, m R p / (γ R p : ℝ≥0∞) = ∑' p', m' (π R) p' / (γ' (π R) p' : ℝ≥0∞) := by
  simp_rw [hγ, hm]
  exact h.tsum_comp_eq R fun p' => m' (π R) p' / (γ' (π R) p' : ℝ≥0∞)

/-- **The positive rule floor (RF) transfers both ways** along a merge. Here the charge is pulled
back and the shares are share-consistent. -/
theorem hasPositiveRuleFloor_iff (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p)) :
    G.HasPositiveRuleFloor γ m ↔ G'.HasPositiveRuleFloor γ' m' := by
  refine ⟨fun hrf a => ?_, fun hrf R => by rw [h.tsum_div_eq hγ hm]; exact hrf (π R)⟩
  obtain ⟨R, rfl⟩ := h.surjective a
  rw [← h.tsum_div_eq hγ hm]
  exact hrf R

/-- **Share profiles transfer both ways** along a merge, for share-consistent shares. -/
theorem isShareProfile_iff (h : G.IsBisimulationMerge G' s π f)
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hm : ∀ R p, m R p = m' (π R) (f R p)) : G.IsShareProfile m ↔ G'.IsShareProfile m' := by
  have hsc : ∀ R, G.shareScale m R = G'.shareScale m' (π R) := fun R => by
    rw [shareScale_apply, shareScale_apply]
    simp_rw [hm]
    exact h.tsum_comp_eq R (m' (π R))
  constructor
  · rintro ⟨hpos, hone⟩
    refine ⟨fun a p' => ?_, fun a => ?_⟩
    · obtain ⟨R, rfl⟩ := h.surjective a
      obtain ⟨p, rfl⟩ := (h.bijective R).2 p'
      rw [← hm]
      exact hpos R p
    · obtain ⟨R, rfl⟩ := h.surjective a
      rw [← hsc]
      exact hone R
  · rintro ⟨hpos, hone⟩
    exact ⟨fun R p => by rw [hm]; exact hpos _ _, fun R => by rw [hsc]; exact hone _⟩

/-- **A charge floor transfers both ways** along a merge, for a pulled-back charge. -/
theorem hasChargeFloor_iff (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) : G.HasChargeFloor γ ↔ G'.HasChargeFloor γ' := by
  constructor
  · rintro ⟨c, hc, hle⟩
    refine ⟨c, hc, fun a p' => ?_⟩
    obtain ⟨R, rfl⟩ := h.surjective a
    obtain ⟨p, rfl⟩ := (h.bijective R).2 p'
    rw [← hγ]
    exact hle R p
  · rintro ⟨c, hc, hle⟩
    exact ⟨c, hc, fun R p => by rw [hγ]; exact hle _ _⟩

/-- **The stages of productive rules are read through the merge**:
`R ∈ Prod_k(G) ↔ π R ∈ Prod_k(G')`. -/
theorem mem_prodStage_iff (h : G.IsBisimulationMerge G' s π f) (k : ℕ) (R : V) :
    R ∈ G.prodStage k ↔ π R ∈ G'.prodStage k := by
  classical
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    rw [mem_prodStage_succ, mem_prodStage_succ]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨f R p, fun b hb => ?_⟩
      rw [h.mult_eq] at hb
      have hmem : b ∈ ((G.mult R p).mapDomain π).support := Finsupp.mem_support_iff.2 hb
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
      exact (ih S).1 (hp S (Finsupp.mem_support_iff.1 hS))
    · rintro ⟨p', hp'⟩
      obtain ⟨p, rfl⟩ := (h.bijective R).2 p'
      refine ⟨p, fun S hS => (ih S).2 (hp' (π S) ?_)⟩
      rw [h.mult_eq]
      exact Finsupp.mapDomain_apply_ne_zero_of_ne_zero hS

/-- **Productivity is read through the merge.** -/
theorem isProductive_iff (h : G.IsBisimulationMerge G' s π f) (R : V) :
    G.IsProductive R ↔ G'.IsProductive (π R) := by
  simp only [isProductive_iff_exists_mem_prodStage, h.mem_prodStage_iff]

/-- **The productive depth is read through the merge.** -/
theorem depth_eq (h : G.IsBisimulationMerge G' s π f) (R : V) : G.depth R = G'.depth (π R) := by
  classical
  simp only [depth, h.mem_prodStage_iff]

/-- **A productive skeleton merges onto a productive one, and conversely.** -/
theorem productive_iff (h : G.IsBisimulationMerge G' s π f) : G.Productive ↔ G'.Productive := by
  refine ⟨fun hG a => ?_, fun hG R => (h.isProductive_iff R).2 (hG _)⟩
  obtain ⟨R, rfl⟩ := h.surjective a
  exact (h.isProductive_iff R).1 (hG R)

/-- **Exact along a merge onto finitely many rules, with no productive skeleton**: under a floor of
the charge of `G'`, a share profile share-consistent with a pulled-back charge is exact. -/
theorem isExactProfile_of_hasChargeFloor [Finite W] (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p))
    (hsp : G.IsShareProfile m) (hγ' : G'.HasChargeFloor γ') :
    G.IsExactProfile γ m :=
  (h.isPricingLumpingOf hγ hm).isPricingLumpable.isExactProfile hsp
    ((h.hasChargeFloor_iff hγ).2 hγ')

/-- **Bounded along a merge onto finitely many rules**: under a floor of the charge of `G'`, on a
productive `G`, a share profile share-consistent with a pulled-back charge has a bounded least
fixed point. -/
theorem mem_boundedChargeProfiles [Finite W] (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p))
    (hG : G.Productive) (hsp : G.IsShareProfile m) (hγ' : G'.HasChargeFloor γ') :
    m ∈ G.boundedChargeProfiles γ :=
  (h.isPricingLumpingOf hγ hm).isPricingLumpable.mem_boundedChargeProfiles hG hsp
    ((h.hasChargeFloor_iff hγ).2 hγ')

end IsBisimulationMerge

/-- **A positive charge on a finite skeleton has a floor**: with finitely many rules and finitely
many productions at every rule, the least charge of a production is attained and positive. -/
theorem IsPositiveCharge.hasChargeFloor_of_finite {G : CountableSkeleton V} [Finite V]
    (hG : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) :
    G.HasChargeFloor γ := by
  have : ∀ R, Finite (G.Production R) := hG
  obtain ⟨c, hc, h⟩ := Finite.exists_pos_le_of_forall_pos
    (f := fun x : Σ R, G.Production R => γ x.1 x.2) fun x => hγ _ _
  exact ⟨c, hc, fun R p => h ⟨R, p⟩⟩

namespace IsBisimulationMerge

variable {G : CountableSkeleton V} {G' : CountableSkeleton W} {s : V} {π : V → W}
  {f : ∀ R, G.Production R → G'.Production (π R)}

/-- **Merges onto a finite skeleton price exactly.** Let `(π, f)` merge a countable skeleton `G`
onto a finite skeleton `G'` (finitely many rules, finitely many productions at every rule), with a
charge `γ'` positive on every production of `G'` pulled back to `γ`, and a share profile `sp`
share-consistent with `sp'`, on a productive `G`. Then the charged operator commutes with the merge,
each rule's harmonic sum is its image's and the positive rule floor (RF) holds, `Γ̄_sp = Γ̄'_{sp'} ∘
π` (which needs no floor), the mean matrices of the pricing outputs at class-constant vectors lump,
and the profile is exact and bounded. -/
theorem pricing_of_finite [Finite W] (h : G.IsBisimulationMerge G' s π f)
    (hG' : G'.HasFiniteProductions) (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} {sp' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ' : G'.IsPositiveCharge γ') (hγ : ∀ R p, γ R p = γ' (π R) (f R p))
    (hsp : G.IsShareProfile sp) (hsp' : ∀ R p, sp R p = sp' (π R) (f R p)) :
    (∀ x : W → ℝ≥0∞, G.chargedPhiAtShares γ sp (x ∘ π) = G'.chargedPhiAtShares γ' sp' x ∘ π) ∧
      (∀ R, ∑' p, sp R p / (γ R p : ℝ≥0∞) = ∑' p', sp' (π R) p' / (γ' (π R) p' : ℝ≥0∞)) ∧
      G.HasPositiveRuleFloor γ sp ∧
      G.chargedLfp γ sp = G'.chargedLfp γ' sp' ∘ π ∧
      (∀ x : W → ℝ≥0∞, NonnegKernel.IsLumpingOf π (G.meanMatrix (G.pricingOutput γ sp (x ∘ π)))
        (G'.meanMatrix (G'.pricingOutput γ' sp' x))) ∧
      G.IsExactProfile γ sp ∧ sp ∈ G.boundedChargeProfiles γ := by
  have hL := h.isPricingLumpingOf hγ hsp'
  have hfl : G'.HasChargeFloor γ' := hγ'.hasChargeFloor_of_finite hG'
  refine ⟨hL.chargedPhiAtShares_comp, h.tsum_div_eq hγ hsp', ?_, hL.chargedLfp_eq_comp,
    fun x => (hL.isLumpingOf_pricingOutput x).isLumpingOf_meanMatrix,
    h.isExactProfile_of_hasChargeFloor hγ hsp' hsp hfl,
    h.mem_boundedChargeProfiles hγ hsp' hG hsp hfl⟩
  exact ((h.hasChargeFloor_iff hγ).2 hfl).hasPerRuleChargeFloor
    |>.hasPositiveRuleFloor_of_isShareProfile hsp

/-- **One share-consistent profile per pulled-back law.** Let `(π, f)` merge a productive countable
skeleton `G` onto a finite skeleton `G'`, with a charge `γ'` positive on every production of `G'`
pulled back to `γ`. A share profile `sp` share-consistent with `sp'` whose chart is the pullback
`Q' ∘ f` of a law `Q'` on `G'` is the pullback of the exact read-off of `Q'`. The productive
skeleton is not needed:
`CountableSkeleton.IsBisimulationMerge.eq_chartInv_of_chart_eq_of_finite`. -/
theorem eq_chartInv_of_chart_eq [Finite W] (h : G.IsBisimulationMerge G' s π f)
    (hG' : G'.HasFiniteProductions) (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} {sp' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ' : G'.IsPositiveCharge γ') (hγ : ∀ R p, γ R p = γ' (π R) (f R p))
    (hsp : G.IsShareProfile sp) (hsp' : ∀ R p, sp R p = sp' (π R) (f R p)) (Q' : G'.ProperLaw)
    (hQ : ∀ R p, G.chart γ sp R p = Q'.rows (π R) (f R p)) (R : V) (p : G.Production R) :
    sp R p = G'.chartInv γ' Q' (π R) (f R p) := by
  have hfl : G'.HasChargeFloor γ' := hγ'.hasChargeFloor_of_finite hG'
  have hprod : G'.Productive := h.productive_iff.1 hG
  have hsp'G : G'.IsShareProfile sp' := (h.isShareProfile_iff hsp').1 hsp
  have hex : G'.IsExactProfile γ' sp' :=
    ((h.isPricingLumpingOf hγ hsp').isExactProfile_iff h.surjective).1
      (h.isExactProfile_of_hasChargeFloor hγ hsp' hsp hfl)
  have hchart : G'.chart γ' sp' = Q'.rows := by
    funext a p'
    obtain ⟨R, rfl⟩ := h.surjective a
    obtain ⟨p, rfl⟩ := (h.bijective R).2 p'
    rw [← h.chart_comp hγ hsp', hQ]
  obtain ⟨Q'', hQ'', hrows⟩ := (bijOn_chart hprod hfl).mapsTo ⟨hsp'G, hex⟩
  have hQeq : Q'' = Q' := ProperLaw.ext <| funext fun a => PMF.ext fun p' =>
    congrFun (congrFun (hrows.trans hchart) a) p'
  rw [hQeq] at hQ''
  rw [(chartInv_eq_iff_chart_eq hprod hfl hsp'G hex hQ'').2 hchart, hsp']

end IsBisimulationMerge

end CountableSkeleton

/-! ### The finite merge as an instance -/

namespace Merge

variable {V W : Type*} [Fintype V] [Fintype W] {G : Skeleton V} {s : V} {H : Skeleton W}

open Classical in
/-- **The multiplicities of an image production are the class counts**: along a merge of finite
skeletons, the references of the image of `p` to `b` number those of `p` to the rules over `b`. -/
theorem mult_eq_sum (μ : Merge G s H) (R : V) (p : G.Production R) (b : W) :
    H.mult (μ.vmap R) (μ.emap R p) b = ∑ S, if μ.vmap S = b then G.mult R p S else 0 := by
  have he := Fintype.card_congr ((μ.ref R p).subtypeEquiv (p := fun x => x.1 = b)
    (q := fun y => μ.vmap y.1 = b) fun x => by rw [μ.ref_fst])
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma, Fintype.card_subtype,
    Finset.card_filter, Fintype.sum_sigma] at he
  simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_const, apply_ite Finset.card,
    Finset.card_univ, Finset.card_empty, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at he
  exact he

/-- **A bisimulation merge of finite skeletons is a bisimulation merge of their countable
skeletons.** -/
theorem IsBisimulation.isBisimulationMerge (μ : Merge G s H) (hμ : μ.IsBisimulation)
     :
    (G.toCountableSkeleton).IsBisimulationMerge (H.toCountableSkeleton) s μ.vmap
      μ.emap where
  surjective := μ.vmap_surjective
  start_fiber := μ.start_fiber
  bijective := hμ
  mult_eq R p := by
    classical
    ext b
    change H.mult (μ.vmap R) (μ.emap R p) b = _
    rw [μ.mult_eq_sum]
    rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_subset (Finset.subset_univ ((G.toCountableSkeleton).mult R p).support)]
    · exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp_all
    · intro S _ hS
      rw [Finsupp.notMem_support_iff.1 hS]
      simp

end Merge

end PricedGrammars
