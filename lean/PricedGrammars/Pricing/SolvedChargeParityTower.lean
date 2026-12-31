/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.CharP.IntermediateField
public import PricedGrammars.Pricing.SolvedChargeParityCone
public import PricedGrammars.Skeleton.ComponentStructure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Pricing.SolvedChargeAlgebraic
import PricedGrammars.Pricing.SolvedChargeParityEmbedding

/-!
# Two real conjugates in the field of solved charges

At a positive rational charge and positive rational unnormalised shares on a productive skeleton in
which every component has a rule on all its cycles, every irrational element of the field generated
over `ℚ` by the solved charges has two distinct real roots of its minimal polynomial.

## Main results

* `PricedGrammars.Skeleton.CycleCutRule` — every component has a rule such that the references
  among the other rules of the component contain no cycle.
* `PricedGrammars.Skeleton.cycleCutRule_of_component_eq_singleton`,
  `PricedGrammars.Skeleton.cycleCutRule_of_forall_isAcyclicComponent` — a skeleton whose cyclic
  components are single rules has such a rule in every component; in particular one without cycles.
* `PricedGrammars.Skeleton.exists_two_real_roots_of_real_embeddings` — the field step: for subfields
  `F ≤ E` of `ℝ` with `E` algebraic over `ℚ`, an element of `E` outside `F`, when every
  `ℚ`-embedding of `E` over `F` is real, has two real conjugates.
* `PricedGrammars.Skeleton.im_embedding_chargedLfp_eq_zero_of_refClosed` — the embedding lemma for
  a component, needing the solved charges only on a set of rules containing it and its references.
* `PricedGrammars.Skeleton.exists_top_component` — a nonempty reference-closed set has a component
  whose removal leaves a reference-closed set.
* `PricedGrammars.Skeleton.exists_two_real_roots_of_mem_adjoin_chargedLfp` — the result.

## Modeling decisions

* The field of solved charges is `IntermediateField.adjoin ℚ (Set.range (G.chargedLfp γ m))`.
* "Irrational" is `α ∉ Set.range ((↑) : ℚ → ℝ)`.
* The hypothesis is stated for every rule's component; an acyclic component satisfies it with any
  of its rules.

## Scope

* Skeletons with a component having no rule on all its cycles are not treated here.

## Tags

solved charge, conjugates, tower of fields, component
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A rule on every cycle of every component**: each component has a rule `R₀` such that the
references among the component's other rules contain no cycle. -/
def CycleCutRule (G : Skeleton V) : Prop :=
  ∀ R, ∃ R₀ ∈ Condensation.component G R,
    ∀ S, ¬ Relation.TransGen (OffRule G (Condensation.component G R) R₀) S S

/-- **Single-rule components have a cut rule**: when every cyclic component is a single rule, every
component has a rule on all its cycles. -/
theorem cycleCutRule_of_component_eq_singleton
    (h : ∀ R, ¬ Condensation.IsAcyclicComponent G R → Condensation.component G R = {R}) :
    CycleCutRule G := by
  intro R
  have hR : Condensation.component G R = {R} := by
    by_cases ha : Condensation.IsAcyclicComponent G R
    · exact ha.1
    · exact h R ha
  refine ⟨R, Condensation.mem_component_self G R, fun S hS => ?_⟩
  obtain ⟨T, hST, -⟩ := Relation.TransGen.head'_iff.1 hS
  have hmem := hST.2.1
  rw [hR, Finset.mem_singleton] at hmem
  exact hST.2.2.2.1 hmem

/-- **Without cycles every component has a cut rule.** -/
theorem cycleCutRule_of_forall_isAcyclicComponent
    (h : ∀ R, Condensation.IsAcyclicComponent G R) : CycleCutRule G :=
  cycleCutRule_of_component_eq_singleton fun R hR => absurd (h R) hR

/-- **The field step.** If `F ≤ E` are subfields of `ℝ`, every `ℚ`-embedding of `E` into `ℂ` over
the identity of `F` is real valued, and `E` is algebraic over `ℚ`, then an element of `E` outside
`F` has two distinct real roots of its minimal polynomial. -/
theorem exists_two_real_roots_of_real_embeddings (F E : IntermediateField ℚ ℝ) (hFE : F ≤ E)
    (hE : Algebra.IsAlgebraic ℚ E)
    (hreal : ∀ σ : E →ₐ[ℚ] ℂ, (∀ y : E, (y : ℝ) ∈ F → σ y = (y : ℝ)) → ∀ y : E, (σ y).im = 0)
    {α : ℝ} (hα : α ∈ E) (hαF : α ∉ F) :
    ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ Polynomial.aeval z₁ (minpoly ℚ α) = 0 ∧
      Polynomial.aeval z₂ (minpoly ℚ α) = 0 := by
  classical
  let : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  let : Algebra F ℂ := (Complex.ofRealHom.comp (algebraMap F ℝ)).toAlgebra
  have hst1 : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun q ↦ by
    apply Subtype.ext; rfl
  have hst2 : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change ((q : ℚ) : ℂ) = Complex.ofReal (((algebraMap ℚ F) q : F) : ℝ)
    simp
  have hK : ∀ s : E, IsIntegral F s ∧ ((minpoly F s).map (algebraMap F ℂ)).Splits := fun s ↦
    ⟨(hE.isAlgebraic s).isIntegral.tower_top, IsAlgClosed.splits _⟩
  have hint : ∀ s : E, IsIntegral F s := fun s ↦ (hE.isAlgebraic s).isIntegral.tower_top
  set x : E := ⟨α, hα⟩ with hx
  have hxF : ¬ x ∈ (algebraMap F E).range := by
    rintro ⟨f, hf⟩
    have h : (f : ℝ) = α := congrArg Subtype.val hf
    exact hαF (h ▸ f.2)
  have hnat : 1 < (minpoly F x).natDegree := by
    have h1 := minpoly.natDegree_pos (hint x)
    have h2 : (minpoly F x).natDegree ≠ 1 := fun h ↦ hxF (minpoly.natDegree_eq_one_iff.1 h)
    omega
  have hsep : (minpoly F x).Separable :=
    (minpoly.irreducible (hint x)).separable
  obtain ⟨φ₀⟩ : Nonempty (E →ₐ[F] ℂ) := IntermediateField.nonempty_algHom_of_splits hK
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep
    (IsAlgClosed.splits (Polynomial.map (algebraMap F ℂ) (minpoly F x)))
  have hroot₀ : φ₀ x ∈ (minpoly F x).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero (hint x),
      by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  obtain ⟨⟨y, hy⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (hcard ▸ hnat) ⟨φ₀ x, hroot₀⟩
  rw [Polynomial.mem_rootSet] at hy
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hK hy.2
  let toQ : (E →ₐ[F] ℂ) → (E →ₐ[ℚ] ℂ) := fun ψ ↦
    { ψ.toRingHom with commutes' := fun q ↦ by simp }
  have hreal' : ∀ ψ : E →ₐ[F] ℂ, ∀ z : E, (ψ z).im = 0 := fun ψ z ↦
    hreal (toQ ψ) (fun w hw ↦ by
      have : w = algebraMap F E ⟨w, hw⟩ := rfl
      change ψ w = _
      rw [this, ψ.commutes]; rfl) z
  have hne' : y ≠ φ₀ x := fun h ↦ hne (Subtype.ext h)
  have hrt : ∀ ψ : E →ₐ[F] ℂ, Polynomial.aeval ((ψ x).re) (minpoly ℚ α) = 0 := by
    intro ψ
    have h0 : Polynomial.aeval (toQ ψ x) (minpoly ℚ x) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have h1 : minpoly ℚ x = minpoly ℚ α := IntermediateField.minpoly_eq x
    rw [h1] at h0
    have h2 : ((ψ x).re : ℂ) = ψ x := Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2
      (hreal' ψ x))
    have h3 : Polynomial.aeval (((ψ x).re : ℝ) : ℂ) (minpoly ℚ α) =
        ((Polynomial.aeval ((ψ x).re) (minpoly ℚ α) : ℝ) : ℂ) :=
      Polynomial.aeval_algebraMap_apply (A := ℝ) (B := ℂ) _ _
    have h4 : toQ ψ x = ψ x := rfl
    rw [h4, ← h2] at h0
    rw [h3] at h0
    exact_mod_cast h0
  refine ⟨(φ₀ x).re, y.re, ?_, hrt φ₀, ?_⟩
  · intro h
    apply hne'
    have h1 : ((φ₀ x).re : ℂ) = φ₀ x := Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2
      (hreal' φ₀ x))
    have h2 : (y.re : ℂ) = y := Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2
      (by rw [← hφ]; exact hreal' φ x))
    rw [← h1, ← h2, h]
  · have := hrt φ
    rwa [hφ] at this

omit [DecidableEq V] in
/-- **Embeddings are real on a component, with the data outside it only down to the references.**
The variant of `im_embedding_chargedLfp_eq_zero` where `E` need only contain the solved charges on a
set `Z` of rules containing `C` and every rule `C` references. Here `G` is productive, the positive
charge `γ` and the unnormalised shares `m` are rational, and every cycle in `C` passes through a
rule `R₀` of `C`. The field `L` contains the solved charges on `Z` outside `C`, and the embedding
`σ` of `E` fixes every element of `E` that lies in `L`. -/
theorem im_embedding_chargedLfp_eq_zero_of_refClosed (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {C Z : Finset V} {R₀ : V}
    (hR₀ : R₀ ∈ C) (hacyc : ∀ S, ¬ Relation.TransGen (OffRule G C R₀) S S)
    (hCZ : ∀ S ∈ C, S ∈ Z ∧ ∀ T, Condensation.Refs G S T → T ∈ Z)
    (E L : IntermediateField ℚ ℝ) (hE : ∀ S ∈ Z, G.chargedLfp γ m S ∈ E)
    (hL : ∀ S ∈ Z, S ∉ C → G.chargedLfp γ m S ∈ L) (σ : E →ₐ[ℚ] ℂ)
    (hσ : ∀ y : E, (y : ℝ) ∈ L → σ y = (y : ℝ)) :
    ∀ S (hS : S ∈ C), (σ ⟨G.chargedLfp γ m S, hE S (hCZ S hS).1⟩).im = 0 := by
  classical
  choose cγ hcγ using hγq
  choose cm hcm using hmq
  set g : V → E := fun T ↦ if h : T ∈ Z then ⟨G.chargedLfp γ m T, hE T h⟩ else 0 with hg
  set x : V → ℂ := fun T ↦ if T ∈ Z then σ (g T) else (G.chargedLfp γ m T : ℂ) with hxdef
  have hgv : ∀ T (h : T ∈ Z), g T = ⟨G.chargedLfp γ m T, hE T h⟩ := fun T h ↦ by
    simp [hg, h]
  have hxg : ∀ S ∈ C, ∀ p : G.Production S, ∀ T, (G.mult S p T : ℂ) * x T =
      (G.mult S p T : ℂ) * σ (g T) := by
    intro S hS p T
    by_cases hT : G.mult S p T = 0
    · simp [hT]
    · have : T ∈ Z := (hCZ S hS).2 T ⟨p, hT⟩
      simp [hxdef, this]
  have hxS : ∀ S ∈ C, x S = σ (g S) := fun S hS ↦ by simp [hxdef, (hCZ S hS).1]
  have hEq : ∀ S ∈ C, g S * ∑ p : G.Production S, (cm S p : E) *
      ((cγ S p : E) + ∑ T, (G.mult S p T : E) * g T)⁻¹ = (G.n S : E) := by
    intro S hS
    apply Subtype.ext
    have := chargedLfp_mul_sum_eq hG hγ hm S
    simp only [Skeleton.prodCharge] at this
    simp only [hcγ, hcm] at this
    have hinner : ∀ p : G.Production S, ∑ T, (G.mult S p T : ℝ) * ((g T : E) : ℝ) =
        ∑ T, (G.mult S p T : ℝ) * G.chargedLfp γ m T := by
      intro p
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hT : G.mult S p T = 0
      · simp [hT]
      · rw [hgv T ((hCZ S hS).2 T ⟨p, hT⟩)]
    have hgS : ((g S : E) : ℝ) = G.chargedLfp γ m S := by rw [hgv S (hCZ S hS).1]
    push_cast
    simp only [hinner, hgS]
    exact_mod_cast this
  intro S hS
  have hsol : IsComponentSolution G γ m C x := by
    refine ⟨fun T hT ↦ ⟨G.chargedLfp γ m T, chargedLfp_pos hG hγ hm T, ?_⟩, fun S hS ↦ ?_⟩
    · by_cases hTZ : T ∈ Z
      · simp only [hxdef, hTZ, if_true]
        rw [hgv T hTZ]
        exact hσ _ (hL T hTZ hT)
      · simp [hxdef, hTZ]
    · have := congrArg σ (hEq S hS)
      simp only [map_mul, map_sum, map_add, map_inv₀, map_natCast, map_ratCast] at this
      rw [hxS S hS]
      simp only [cprodCharge, hcγ, hcm]
      simp only [hxg S hS]
      simpa using this
  have := im_eq_zero_of_component_solution hγ hm hR₀ hacyc hsol S hS
  rwa [hxS S hS, hgv S (hCZ S hS).1] at this

omit [Fintype V] in
/-- An embedding of an adjoined field that is real on the generators is real everywhere. -/
theorem im_embedding_adjoin_eq_zero (S : Set ℝ) (σ : IntermediateField.adjoin ℚ S →ₐ[ℚ] ℂ)
    (hS : ∀ (s : ℝ) (h : s ∈ S), (σ ⟨s, IntermediateField.subset_adjoin ℚ S h⟩).im = 0)
    (y : IntermediateField.adjoin ℚ S) : (σ y).im = 0 := by
  have key : ∀ (x : ℝ) (hx : x ∈ IntermediateField.adjoin ℚ S), ∃ r : ℝ, σ ⟨x, hx⟩ = r := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact ⟨_, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hS x hx))).symm⟩
    | algebraMap q =>
      refine ⟨q, ?_⟩
      have : (⟨algebraMap ℚ ℝ q, IntermediateField.algebraMap_mem _ _⟩ :
          IntermediateField.adjoin ℚ S) = algebraMap ℚ _ q := rfl
      rw [this, σ.commutes]; simp
    | add x y hx hy ihx ihy =>
      obtain ⟨r, hr⟩ := ihx; obtain ⟨t, ht⟩ := ihy
      refine ⟨r + t, ?_⟩
      have : (⟨x + y, add_mem hx hy⟩ : IntermediateField.adjoin ℚ S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, hr, ht]; push_cast; rfl
    | inv x hx ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r⁻¹, ?_⟩
      have : (⟨x⁻¹, inv_mem hx⟩ : IntermediateField.adjoin ℚ S) = (⟨x, hx⟩)⁻¹ := rfl
      rw [this, map_inv₀, hr]; push_cast; rfl
    | mul x y hx hy ihx ihy =>
      obtain ⟨r, hr⟩ := ihx; obtain ⟨t, ht⟩ := ihy
      refine ⟨r * t, ?_⟩
      have : (⟨x * y, mul_mem hx hy⟩ : IntermediateField.adjoin ℚ S) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul, hr, ht]; push_cast; rfl
  obtain ⟨r, hr⟩ := key y.1 y.2
  have : (σ y) = r := hr
  rw [this]; simp

/-- The field generated over `ℚ` by the solved charges on a set of rules. -/
noncomputable abbrev chargeField (G : Skeleton V) (γ m : G.ProdFun) (D : Finset V) :
    IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (G.chargedLfp γ m '' (D : Set V))

/-- **A top component**: a nonempty reference-closed set `D` of rules has a rule whose component
lies in `D` and is such that removing it leaves a reference-closed set. -/
theorem exists_top_component {D : Finset V} (hD : ∀ S ∈ D, ∀ T, Condensation.Refs G S T → T ∈ D)
    (hne : D.Nonempty) : ∃ R ∈ D, Condensation.component G R ⊆ D ∧
      ∀ S ∈ D \ Condensation.component G R, ∀ T, Condensation.Refs G S T →
        T ∈ D \ Condensation.component G R := by
  classical
  let r : V → V → Prop := fun x a ↦ Condensation.ReachByStep G x a ∧
      ¬ Condensation.ReachByStep G a x
  have wf : WellFounded r := by
    have : IsTrans V r := ⟨fun a b c hab hbc ↦ ⟨hab.1.trans hbc.1, fun h ↦ hbc.2 (h.trans hab.1)⟩⟩
    have : Std.Irrefl r := ⟨fun a h ↦ h.2 h.1⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨R, hRD, hmin⟩ := wf.has_min (D : Set V) hne
  have hreach : ∀ S ∈ D, ∀ T, Condensation.ReachByStep G S T → T ∈ D := by
    intro S hS T hST
    induction hST with
    | single h => exact hD _ hS _ h
    | tail _ h ih => exact hD _ ih _ h
  have hA : ∀ T ∈ D, Condensation.ReachByStep G T R → T ∈ Condensation.component G R := by
    intro T hT hTR
    rw [Condensation.mem_component_iff]
    by_cases h : Condensation.ReachByStep G R T
    · exact Or.inr ⟨h, hTR⟩
    · exact absurd ⟨hTR, h⟩ (hmin T hT)
  refine ⟨R, hRD, fun S hS ↦ ?_, fun S hS T hST ↦ ?_⟩
  · rcases (Condensation.mem_component_iff G R S).1 hS with rfl | ⟨h, _⟩
    · exact hRD
    · exact hreach R hRD S h
  · rw [Finset.mem_sdiff] at hS ⊢
    refine ⟨hD S hS.1 T hST, fun hT ↦ hS.2 ?_⟩
    apply hA S hS.1
    have hTR : T = R ∨ Condensation.ReachByStep G T R := by
      rcases (Condensation.mem_component_iff G R T).1 hT with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    rcases hTR with rfl | h
    · exact Relation.TransGen.single hST
    · exact Relation.TransGen.head hST h

/-- **Two real conjugates for irrational elements of the field of solved charges.** Under
`CycleCutRule`, the field of solved charges is built over reference-closed sets of rules, one
component at a time, and each step satisfies the hypothesis of the field step by
`im_embedding_chargedLfp_eq_zero_of_refClosed`. The induction is on the number of rules of a
reference-closed set, removing one top component at a time; it uses only that the component has a
rule on all its cycles. Here `G` is productive, `γ` is a positive charge, `m` are unnormalised
shares, and both are rational. -/
theorem exists_two_real_roots_of_mem_adjoin_chargedLfp (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hcut : CycleCutRule G) {α : ℝ}
    (hα : α ∈ IntermediateField.adjoin ℚ (Set.range (G.chargedLfp γ m)))
    (hirr : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ Polynomial.aeval z₁ (minpoly ℚ α) = 0 ∧
      Polynomial.aeval z₂ (minpoly ℚ α) = 0 := by
  classical
  have hint : ∀ S, IsIntegral ℚ (G.chargedLfp γ m S) := fun S ↦
    (isAlgebraic_chargedLfp_of_rat hG hγq hmq hγ hm S).isIntegral
  have main : ∀ n, ∀ D : Finset V, D.card = n → (∀ S ∈ D, ∀ T, Condensation.Refs G S T → T ∈ D) →
      ∀ α : ℝ, α ∈ chargeField G γ m D → α ∉ Set.range ((↑) : ℚ → ℝ) →
      ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ Polynomial.aeval z₁ (minpoly ℚ α) = 0 ∧
        Polynomial.aeval z₂ (minpoly ℚ α) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro D hn hD α hα hirr
    rcases D.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have : α ∈ (⊥ : IntermediateField ℚ ℝ) := by
        simpa [chargeField] using hα
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 this
      exact hirr ⟨q, by simpa using hq⟩
    obtain ⟨R, hRD, hsub, hcl⟩ := exists_top_component hD hne
    set C := Condensation.component G R with hC
    have hlt : (D \ C).card < n := by
      rw [← hn]
      exact Finset.card_lt_card
        (Finset.sdiff_ssubset hsub ⟨R, Condensation.mem_component_self G R⟩)
    by_cases hαF : α ∈ chargeField G γ m (D \ C)
    · exact ih _ hlt (D \ C) rfl hcl α hαF hirr
    · obtain ⟨R₀, hR₀, hacyc⟩ := hcut R
      have hFE : chargeField G γ m (D \ C) ≤ chargeField G γ m D :=
        IntermediateField.adjoin.mono _ _ _ (Set.image_mono (by simp))
      have hEalg : Algebra.IsAlgebraic ℚ (chargeField G γ m D) :=
        IntermediateField.isAlgebraic_adjoin (by
          rintro _ ⟨S, _, rfl⟩; exact hint S)
      refine exists_two_real_roots_of_real_embeddings _ _ hFE hEalg ?_ hα hαF
      intro σ hσ
      refine im_embedding_adjoin_eq_zero _ σ ?_
      rintro _ ⟨T, hT, rfl⟩
      by_cases hTC : T ∈ C
      · have hgen : ∀ S ∈ D, G.chargedLfp γ m S ∈ chargeField G γ m D := fun S hS ↦
          IntermediateField.subset_adjoin ℚ _ ⟨S, hS, rfl⟩
        exact im_embedding_chargedLfp_eq_zero_of_refClosed hG hγq hmq hγ hm hR₀ hacyc
          (fun S hS ↦ ⟨hsub hS, fun T hT ↦ hD S (hsub hS) T hT⟩)
          (chargeField G γ m D) (chargeField G γ m (D \ C)) hgen
          (fun S hS hSC ↦ IntermediateField.subset_adjoin ℚ _
            ⟨S, Finset.mem_sdiff.2 ⟨hS, hSC⟩, rfl⟩) σ hσ T hTC
      · have hmem : G.chargedLfp γ m T ∈ chargeField G γ m (D \ C) :=
          IntermediateField.subset_adjoin ℚ _ ⟨T, Finset.mem_sdiff.2 ⟨hT, hTC⟩, rfl⟩
        have := hσ ⟨_, IntermediateField.subset_adjoin ℚ _ ⟨T, hT, rfl⟩⟩ hmem
        rw [this]; simp
  refine main _ Finset.univ rfl (fun _ _ _ _ ↦ Finset.mem_univ _) α ?_ hirr
  simpa [chargeField] using hα

end Skeleton

end PricedGrammars
