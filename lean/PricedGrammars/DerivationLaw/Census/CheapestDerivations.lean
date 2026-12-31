/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
import PricedGrammars.Classical.InformationTheory.CountableGibbs
import PricedGrammars.Skeleton.NodeCountFiberFinite

/-!
# The cheapest derivations and the uniform law on them

At a charge `γ` positive on every production of a productive grammar, the least
accumulated charge `Γ_min(R) = inf_τ Γ_γ(τ)` over the derivations from a rule `R` (defined as
`Skeleton.minDerivationCharge`) is attained, and only finitely many derivations attain it.
It is at most `γ(p) + Σ_S c_p(S)·Γ_min(S)` for every production `p` of `R`, and a derivation is
cheapest exactly when every production it applies is a cheapest production of its rule (one
attaining that bound): the cheapest derivations are the derivations of the mask
`Skeleton.cheapestMask γ`.

Among the laws on the derivations from `s` with expected charge `Γ_min(s)`, the uniform
law on the cheapest derivations has the greatest entropy, the logarithm of their number, and it is
the only law that attains it. On a finite derivation set the same holds at the greatest
accumulated charge with the dearest derivations. At a rule with finitely many derivations, and at
any real charge, a derivation is dearest exactly when every production it applies is a dearest
production of its rule: the dearest derivations are the derivations of the mask
`Skeleton.dearestMask γ`.

## Main results

* `Skeleton.exists_pathStat_eq_minDerivationCharge` — the least accumulated charge is
  attained at every rule.
* `Skeleton.finite_setOf_pathStat_le` — finitely many derivations have accumulated charge at most
  any given bound.
* `Skeleton.minDerivationCharge_le_prodCharge` —
  `Γ_min(R) ≤ γ(p) + Σ_S c_p(S)·Γ_min(S)`.
* `Skeleton.pathStat_eq_minDerivationCharge_iff` — a derivation is cheapest exactly when all
  its production applications are cheapest productions.
* `Skeleton.finite_setOf_pathStat_eq_minDerivationCharge`,
  `Skeleton.hasSum_uniform_cheapest`, `Skeleton.negMulLog_le_log_card_cheapest` — the
  cheapest set is finite, the uniform law on it has expected charge `Γ_min(s)`, and it
  is the unique law of greatest entropy at that expected charge.
* `Skeleton.hasSum_uniform_dearest`, `Skeleton.negMulLog_le_log_card_dearest` — on a
  finite derivation set the same at the greatest accumulated charge.
* `Skeleton.prodCharge_le_maxDerivationCharge`, `Skeleton.exists_isDearestProduction` — at a rule
  with finitely many derivations the greatest accumulated charge `Γ_max(R)` is the maximum over the
  productions `p` of `R` of `γ(p) + Σ_S c_p(S)·Γ_max(S)`.
* `Skeleton.pathStat_eq_maxDerivationCharge_iff` — there a derivation is dearest exactly when all
  its production applications are dearest productions.

## Modeling decisions

* **Laws are real functions** `q ≥ 0` with `HasSum q 1`; entropies are `tsum`s of
  `Real.negMulLog` carried with their summability.
* **The uniform law on a finite set `A`** gives `1/|A|` on `A` (`Nat.card` of the subtype) and `0`
  off it; decidability of membership is classical. Its entropy bound on an arbitrary index type is
  `InformationTheory.entropy_le_log_card` (in
  `PricedGrammars.Classical.InformationTheory.CountableGibbs`).
* **The greatest accumulated charge** on a finite derivation set is the real supremum
  `⨆ τ, Γ_γ(τ)`, named `Skeleton.maxDerivationCharge`.

## Scope

For the cheapest derivations the attainment and the recursion are stated at a charge positive on
every production of a productive grammar; the finiteness asks only that the charge is positive on
every production. For the dearest the charge is any real one, the grammar is productive and the rule
has finitely many derivations. That the maximum-entropy laws converge to the uniform law on the
cheapest derivations as `θ → ∞` is not stated here.

## Tags

cheapest derivation, least accumulated charge, mask, maximum entropy, uniform law
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter

namespace PricedGrammars

open DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Finitely many derivations have accumulated charge at most any given bound**, at a charge
positive on every production. -/
theorem finite_setOf_pathStat_le {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 < γ R p) (R : V)
    (K : ℝ) : {τ : G.Derivation R | τ.pathStat γ ≤ K}.Finite := by
  obtain ⟨a, ha, hle⟩ := IsPositiveCharge.exists_floor hγ
  refine Set.Finite.subset (s := {τ : G.Derivation R | nodeCount τ ≤ ⌊K / a⌋₊})
    (Set.finite_coe_iff.1 (DerivationSizeCount.instFiniteDerivLe G R _)) fun τ hτ => ?_
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  refine Nat.le_floor ?_
  rw [le_div_iff₀ ha]
  have := Derivation.mul_nodeCount_le_pathStat τ fun u _ => hle u.1 u.2
  linarith

/-- **The least accumulated charge is attained** at every rule of a productive grammar, at a
charge positive on every production. -/
theorem exists_pathStat_eq_minDerivationCharge (hG : G.Productive) {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 < γ R p) (R : V) :
    ∃ τ : G.Derivation R, τ.pathStat γ = G.minDerivationCharge γ R := by
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG R)
  have : Nonempty (G.Derivation R) := ⟨τ₀⟩
  have hF := finite_setOf_pathStat_le hγ R (τ₀.pathStat γ)
  obtain ⟨τ, hτF, hτmin⟩ := hF.exists_minimalFor (fun σ => σ.pathStat γ) _
    ⟨τ₀, show τ₀.pathStat γ ≤ τ₀.pathStat γ from le_rfl⟩
  have hmin : ∀ σ : G.Derivation R, τ.pathStat γ ≤ σ.pathStat γ := fun σ => by
    by_cases hσ : σ.pathStat γ ≤ τ₀.pathStat γ
    · by_contra h
      exact (not_le.1 h).not_ge (hτmin hσ (not_le.1 h).le)
    · exact (show τ.pathStat γ ≤ τ₀.pathStat γ from hτF).trans (not_le.1 hσ).le
  refine ⟨τ, le_antisymm ?_ (minDerivationCharge_le G (fun T q => (hγ T q).le) τ)⟩
  exact le_ciInf hmin

/-- **The recursion bound**: `Γ_min(R) ≤ γ(p) + Σ_S c_p(S)·Γ_min(S)` for every production `p` of
`R`. Here `G` is productive and `γ` a positive charge. -/
theorem minDerivationCharge_le_prodCharge (hG : G.Productive) {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 < γ R p) {R : V} (p : G.Production R) :
    G.minDerivationCharge γ R ≤
      γ R p + ∑ S, (G.mult R p S : ℝ) * G.minDerivationCharge γ S := by
  choose τ hτ using exists_pathStat_eq_minDerivationCharge hG hγ
  have h := minDerivationCharge_le G (fun T q => (hγ T q).le)
    (Derivation.node p fun S _ => τ S)
  rw [Derivation.pathStat_node, Fintype.sum_sigma] at h
  simpa [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- **A derivation is cheapest exactly when all its production applications are cheapest
productions**, on a productive grammar at a charge positive on every production. -/
theorem pathStat_eq_minDerivationCharge_iff (hG : G.Productive)
    {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 < γ R p) {R : V} (τ : G.Derivation R) :
    τ.pathStat γ = G.minDerivationCharge γ R ↔ ∀ u ∈ τ.uses, u.2 ∈ G.cheapestMask γ u.1 := by
  induction τ with
  | @node R p ch ih =>
    have hmin : ∀ S (σ : G.Derivation S), G.minDerivationCharge γ S ≤ σ.pathStat γ :=
      fun S σ => minDerivationCharge_le G (fun T q => (hγ T q).le) σ
    have hsumeq : ∑ c : (S : V) × Fin (G.mult R p S), G.minDerivationCharge γ c.1 =
        ∑ S, (G.mult R p S : ℝ) * G.minDerivationCharge γ S := by
      rw [Fintype.sum_sigma]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbell := minDerivationCharge_le_prodCharge hG hγ p
    rw [Derivation.pathStat_node, Derivation.uses_node]
    simp only [Multiset.mem_cons, Multiset.mem_sum, Finset.mem_univ, true_and,
      forall_eq_or_imp]
    have hge : ∑ c : (S : V) × Fin (G.mult R p S), G.minDerivationCharge γ c.1 ≤
        ∑ c : (S : V) × Fin (G.mult R p S), (ch c.1 c.2).pathStat γ :=
      Finset.sum_le_sum fun c _ => hmin _ _
    constructor
    · intro h
      have hA : G.minDerivationCharge γ R =
          γ R p + ∑ S, (G.mult R p S : ℝ) * G.minDerivationCharge γ S := by linarith
      refine ⟨(mem_cheapestMask G γ p).2 hA, fun u ⟨c, hc⟩ => ((ih c.1 c.2).1 ?_) u hc⟩
      have hsum0 : ∑ c : (S : V) × Fin (G.mult R p S),
          ((ch c.1 c.2).pathStat γ - G.minDerivationCharge γ c.1) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sub_nonneg.2 (hmin _ (ch c.1 c.2))).1
        hsum0 c (Finset.mem_univ _)
      linarith
    · rintro ⟨hA', hall⟩
      have hA := (mem_cheapestMask G γ p).1 hA'
      have hch : ∀ c : (S : V) × Fin (G.mult R p S),
          (ch c.1 c.2).pathStat γ = G.minDerivationCharge γ c.1 :=
        fun c => (ih c.1 c.2).2 fun u hu => hall u ⟨c, hu⟩
      rw [Finset.sum_congr rfl fun c _ => hch c, hsumeq, hA]

/-- **Finitely many derivations are cheapest**: at a charge positive on every production, the
derivations from `s` of least accumulated charge `Γ_min(s)` form a finite set. -/
theorem finite_setOf_pathStat_eq_minDerivationCharge {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 < γ R p) (s : V) :
    {τ : G.Derivation s | τ.pathStat γ = G.minDerivationCharge γ s}.Finite :=
  (finite_setOf_pathStat_le hγ s _).subset fun _ hτ => le_of_eq hτ

/-- **The uniform law on the cheapest derivations.** On a productive grammar, at a charge positive
on every production, the uniform law on the cheapest derivations from `s` is a law, of expected
charge `Γ_min(s)`. -/
theorem hasSum_uniform_cheapest (hG : G.Productive) {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 < γ R p) (s : V) :
    HasSum (fun τ : G.Derivation s => if τ.pathStat γ = G.minDerivationCharge γ s then
      1 / (Nat.card {σ : G.Derivation s // σ.pathStat γ = G.minDerivationCharge γ s} : ℝ)
      else 0) 1 ∧
    HasSum (fun τ : G.Derivation s => (if τ.pathStat γ = G.minDerivationCharge γ s then
      1 / (Nat.card {σ : G.Derivation s // σ.pathStat γ = G.minDerivationCharge γ s} : ℝ)
      else 0) * τ.pathStat γ) (G.minDerivationCharge γ s) := by
  set m := G.minDerivationCharge γ s with hm
  have hmle : ∀ τ : G.Derivation s, m ≤ τ.pathStat γ :=
    fun τ => minDerivationCharge_le G (fun T q => (hγ T q).le) τ
  have hset : ∀ τ : G.Derivation s, (τ.pathStat γ - m = 0) ↔ τ.pathStat γ = m :=
    fun τ => sub_eq_zero
  have hfin : {τ : G.Derivation s | τ.pathStat γ = m}.Finite :=
    (finite_setOf_pathStat_le hγ s m).subset fun τ hτ => le_of_eq hτ
  have hne : {τ : G.Derivation s | τ.pathStat γ = m}.Nonempty :=
    exists_pathStat_eq_minDerivationCharge hG hγ s
  have hfin' : {τ : G.Derivation s | τ.pathStat γ - m = 0}.Finite := by
    simpa only [hset] using hfin
  have hne' : {τ : G.Derivation s | τ.pathStat γ - m = 0}.Nonempty := by
    simpa only [hset] using hne
  have hunif := InformationTheory.hasSum_uniform hfin' hne' (fun τ => τ.pathStat γ) (a := m)
    (fun τ hτ => by linarith)
  simp only [hset] at hunif
  exact hunif

/-- **The cheapest derivations carry the greatest entropy.** On a productive grammar, at a charge
positive on every production: every law on the derivations from `s` of expected
charge `Γ_min(s)` has a summable entropy, at most the logarithm of the number of cheapest
derivations, with equality exactly at the uniform law on them. -/
theorem negMulLog_le_log_card_cheapest (hG : G.Productive) {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 < γ R p) (s : V) (q : G.Derivation s → ℝ)
    (hq0 : ∀ τ, 0 ≤ q τ) (hq : HasSum q 1)
    (hc : HasSum (fun τ => q τ * τ.pathStat γ) (G.minDerivationCharge γ s)) :
    Summable (fun τ => Real.negMulLog (q τ)) ∧
      ∑' τ, Real.negMulLog (q τ) ≤
        Real.log (Nat.card {τ : G.Derivation s //
          τ.pathStat γ = G.minDerivationCharge γ s} : ℝ) ∧
      (∑' τ, Real.negMulLog (q τ) =
          Real.log (Nat.card {τ : G.Derivation s //
            τ.pathStat γ = G.minDerivationCharge γ s} : ℝ) ↔
        ∀ τ, q τ = if τ.pathStat γ = G.minDerivationCharge γ s then
          1 / (Nat.card {σ : G.Derivation s //
            σ.pathStat γ = G.minDerivationCharge γ s} : ℝ) else 0) := by
  set m := G.minDerivationCharge γ s with hm
  have hmle : ∀ τ : G.Derivation s, m ≤ τ.pathStat γ :=
    fun τ => minDerivationCharge_le G (fun T q => (hγ T q).le) τ
  have hset : ∀ τ : G.Derivation s, (τ.pathStat γ - m = 0) ↔ τ.pathStat γ = m :=
    fun τ => sub_eq_zero
  have hfin : {τ : G.Derivation s | τ.pathStat γ = m}.Finite :=
    (finite_setOf_pathStat_le hγ s m).subset fun τ hτ => le_of_eq hτ
  have hne : {τ : G.Derivation s | τ.pathStat γ = m}.Nonempty :=
    exists_pathStat_eq_minDerivationCharge hG hγ s
  have hfin' : {τ : G.Derivation s | τ.pathStat γ - m = 0}.Finite := by
    simpa only [hset] using hfin
  have hne' : {τ : G.Derivation s | τ.pathStat γ - m = 0}.Nonempty := by
    simpa only [hset] using hne
  have hqg : HasSum (fun τ => q τ * (τ.pathStat γ - m)) 0 := by
    have := hc.sub (hq.mul_right m)
    simp only [one_mul, sub_self] at this
    exact this.congr_fun fun τ => by ring
  have := InformationTheory.entropy_le_log_card (fun τ => sub_nonneg.2 (hmle τ)) hfin' hne'
    hq0 hq hqg
  simpa only [hset] using this

/-- **The uniform law on the dearest derivations.** On a productive grammar with finitely many
derivations from `s`, the uniform law on the derivations of greatest accumulated charge is a law,
of expected charge that greatest charge. -/
theorem hasSum_uniform_dearest (hG : G.Productive) (γ : G.ProdFun) (s : V)
    [Finite (G.Derivation s)] :
    HasSum (fun τ : G.Derivation s =>
        if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
          1 / (Nat.card {σ : G.Derivation s //
            σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ} : ℝ) else 0) 1 ∧
      HasSum (fun τ : G.Derivation s =>
        (if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
          1 / (Nat.card {σ : G.Derivation s //
            σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ} : ℝ) else 0) *
          τ.pathStat γ) (⨆ σ : G.Derivation s, σ.pathStat γ) := by
  have := Fintype.ofFinite (G.Derivation s)
  have hbdd : BddAbove (Set.range fun σ : G.Derivation s => σ.pathStat γ) :=
    (Set.finite_range _).bddAbove
  set M := ⨆ σ : G.Derivation s, σ.pathStat γ with hM
  have hleM : ∀ τ : G.Derivation s, τ.pathStat γ ≤ M := fun τ => le_ciSup hbdd τ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG s)
  have hnonempty : Nonempty (G.Derivation s) := ⟨τ₀⟩
  obtain ⟨τM, hτM⟩ := exists_eq_ciSup_of_finite (f := fun σ : G.Derivation s => σ.pathStat γ)
  have hsetM : ∀ τ : G.Derivation s, (M - τ.pathStat γ = 0) ↔ τ.pathStat γ = M :=
    fun τ => by rw [sub_eq_zero, eq_comm]
  have hfinM : {τ : G.Derivation s | M - τ.pathStat γ = 0}.Finite := Set.toFinite _
  have hneM : {τ : G.Derivation s | M - τ.pathStat γ = 0}.Nonempty :=
    ⟨τM, by simp only [Set.mem_ofPred_eq]; rw [hM, ← hτM, sub_self]⟩
  have hunifM := InformationTheory.hasSum_uniform hfinM hneM (fun τ => τ.pathStat γ) (a := M)
    (fun τ hτ => by linarith)
  simp only [hsetM] at hunifM
  exact hunifM

/-- **The dearest derivations carry the greatest entropy at their charge.** On a productive grammar
with finitely many derivations from `s`: every law on them of expected charge the
greatest accumulated charge has entropy at most the logarithm of the number of dearest
derivations, with equality exactly at the uniform law on them. -/
theorem negMulLog_le_log_card_dearest (hG : G.Productive) (γ : G.ProdFun) (s : V)
    [Finite (G.Derivation s)] (q : G.Derivation s → ℝ) (hq0 : ∀ τ, 0 ≤ q τ) (hq : HasSum q 1)
    (hc : HasSum (fun τ => q τ * τ.pathStat γ) (⨆ σ : G.Derivation s, σ.pathStat γ)) :
    ∑' τ, Real.negMulLog (q τ) ≤
        Real.log (Nat.card {τ : G.Derivation s //
          τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ} : ℝ) ∧
      (∑' τ, Real.negMulLog (q τ) =
          Real.log (Nat.card {τ : G.Derivation s //
            τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ} : ℝ) ↔
        ∀ τ, q τ = if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
          1 / (Nat.card {σ : G.Derivation s //
            σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ} : ℝ) else 0) := by
  have := Fintype.ofFinite (G.Derivation s)
  have hbdd : BddAbove (Set.range fun σ : G.Derivation s => σ.pathStat γ) :=
    (Set.finite_range _).bddAbove
  set M := ⨆ σ : G.Derivation s, σ.pathStat γ with hM
  have hleM : ∀ τ : G.Derivation s, τ.pathStat γ ≤ M := fun τ => le_ciSup hbdd τ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG s)
  have hnonempty : Nonempty (G.Derivation s) := ⟨τ₀⟩
  obtain ⟨τM, hτM⟩ := exists_eq_ciSup_of_finite (f := fun σ : G.Derivation s => σ.pathStat γ)
  have hsetM : ∀ τ : G.Derivation s, (M - τ.pathStat γ = 0) ↔ τ.pathStat γ = M :=
    fun τ => by rw [sub_eq_zero, eq_comm]
  have hfinM : {τ : G.Derivation s | M - τ.pathStat γ = 0}.Finite := Set.toFinite _
  have hneM : {τ : G.Derivation s | M - τ.pathStat γ = 0}.Nonempty :=
    ⟨τM, by simp only [Set.mem_ofPred_eq]; rw [hM, ← hτM, sub_self]⟩
  have hqg : HasSum (fun τ => q τ * (M - τ.pathStat γ)) 0 := by
    have := (hq.mul_right M).sub hc
    simp only [one_mul, sub_self] at this
    exact this.congr_fun fun τ => by ring
  have := InformationTheory.entropy_le_log_card (fun τ => sub_nonneg.2 (hleM τ)) hfinM hneM
    hq0 hq hqg
  simp only [hsetM] at this
  exact ⟨this.2.1, this.2.2⟩

end Skeleton

end PricedGrammars

/-! ### The dearest derivations -/

open scoped BigOperators

namespace PricedGrammars

open DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The greatest accumulated charge** `Γ_max(R) = sup_τ Γ_γ(τ)` over the derivations from `R`,
in `ℝ`. JUNK VALUE `0` when `R` has no derivation or the accumulated charges are unbounded
above. -/
noncomputable def maxDerivationCharge (γ : G.ProdFun) (R : V) : ℝ :=
  ⨆ τ : G.Derivation R, τ.pathStat γ

/-- **A dearest production** of `R`: its charge plus the greatest accumulated charges of the rules
it references is the greatest accumulated charge of `R`. -/
def IsDearestProduction (γ : G.ProdFun) (R : V) (p : G.Production R) : Prop :=
  G.maxDerivationCharge γ R = γ R p + ∑ S, (G.mult R p S : ℝ) * G.maxDerivationCharge γ S

open scoped Classical in
/-- **The mask of the dearest derivations** at a charge `γ`: at every rule it keeps the dearest
productions. -/
noncomputable def dearestMask (γ : G.ProdFun) : (R : V) → Finset (G.Production R) :=
  fun R => Finset.univ.filter fun p => G.IsDearestProduction γ R p

/-- The mask of the dearest derivations keeps exactly the dearest productions. -/
@[simp]
lemma mem_dearestMask (γ : G.ProdFun) {R : V} (p : G.Production R) :
    p ∈ G.dearestMask γ R ↔ G.IsDearestProduction γ R p := by
  classical
  simp [dearestMask]

/-- **Finiteness passes to the references**: on a productive skeleton, if the rule `R` has finitely
many derivations and a production of `R` references `S`, then `S` has finitely many derivations. -/
theorem finite_derivation_of_mult_ne_zero (hG : G.Productive) {R : V} [Finite (G.Derivation R)]
    (p : G.Production R) {S : V} (h : G.mult R p S ≠ 0) : Finite (G.Derivation S) := by
  classical
  let d : ∀ T, G.Derivation T := fun T => (G.nonempty_derivation_of_isProductive (hG T)).some
  let f : G.Derivation S → G.Derivation R := fun σ =>
    .node p fun T _ => if h : S = T then h ▸ σ else d T
  refine Finite.of_injective f fun σ σ' hσ => ?_
  have h1 := eq_of_heq (Derivation.node.inj hσ).2
  have h2 := congrFun (congrFun h1 S) ⟨0, Nat.pos_of_ne_zero h⟩
  simpa using h2

/-- At a rule with finitely many derivations no accumulated charge exceeds the greatest. -/
theorem pathStat_le_maxDerivationCharge (γ : G.ProdFun) {R : V} [Finite (G.Derivation R)]
    (τ : G.Derivation R) : τ.pathStat γ ≤ G.maxDerivationCharge γ R :=
  le_ciSup (f := fun σ : G.Derivation R => σ.pathStat γ) (Set.finite_range _).bddAbove τ

/-- **The greatest accumulated charge is attained** at a rule with finitely many derivations and at
least one. -/
theorem exists_pathStat_eq_maxDerivationCharge (γ : G.ProdFun) (R : V)
    [Finite (G.Derivation R)] [Nonempty (G.Derivation R)] :
    ∃ τ : G.Derivation R, τ.pathStat γ = G.maxDerivationCharge γ R :=
  exists_eq_ciSup_of_finite (f := fun σ : G.Derivation R => σ.pathStat γ)

/-- The sum over the references of a production of the greatest accumulated charges is the sum over
the rules with multiplicity. -/
theorem sum_refs_maxDerivationCharge (γ : G.ProdFun) {R : V} (p : G.Production R) :
    ∑ c : (S : V) × Fin (G.mult R p S), G.maxDerivationCharge γ c.1 =
      ∑ S, (G.mult R p S : ℝ) * G.maxDerivationCharge γ S := by
  rw [Fintype.sum_sigma]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The recursion bound**: on a productive skeleton, at a rule `R` with finitely many derivations,
`γ(p) + Σ_S c_p(S)·Γ_max(S) ≤ Γ_max(R)` for every production `p` of `R`. -/
theorem prodCharge_le_maxDerivationCharge (hG : G.Productive) (γ : G.ProdFun) {R : V}
    [Finite (G.Derivation R)] (p : G.Production R) :
    γ R p + ∑ S, (G.mult R p S : ℝ) * G.maxDerivationCharge γ S ≤
      G.maxDerivationCharge γ R := by
  have hex : ∀ S, ∃ τ : G.Derivation S,
      G.mult R p S ≠ 0 → τ.pathStat γ = G.maxDerivationCharge γ S := fun S => by
    have := G.nonempty_derivation_of_isProductive (hG S)
    by_cases h : G.mult R p S = 0
    · exact ⟨this.some, fun h' => absurd h h'⟩
    · have := finite_derivation_of_mult_ne_zero hG p h
      obtain ⟨τ, hτ⟩ := exists_pathStat_eq_maxDerivationCharge γ S
      exact ⟨τ, fun _ => hτ⟩
  choose τ hτ using hex
  have h := pathStat_le_maxDerivationCharge γ (Derivation.node p fun S _ => τ S)
  rw [Derivation.pathStat_node, Finset.sum_congr rfl fun c _ =>
    hτ c.1 (Nat.ne_of_gt (Fin.pos c.2)), sum_refs_maxDerivationCharge] at h
  exact h

/-- **A derivation is dearest exactly when every production it applies is a dearest production**:
on a productive skeleton, at any real charge and at a rule `R` with finitely many derivations, a
derivation from `R` has the greatest accumulated charge if and only if every production it applies
belongs to the mask `dearestMask γ`. -/
theorem pathStat_eq_maxDerivationCharge_iff (hG : G.Productive) (γ : G.ProdFun) {R : V}
    [hR : Finite (G.Derivation R)] (τ : G.Derivation R) :
    τ.pathStat γ = G.maxDerivationCharge γ R ↔ ∀ u ∈ τ.uses, u.2 ∈ G.dearestMask γ u.1 := by
  revert hR
  induction τ with
  | @node R p ch ih =>
    intro hR
    have hfin : ∀ c : (S : V) × Fin (G.mult R p S), Finite (G.Derivation c.1) := fun c =>
      finite_derivation_of_mult_ne_zero hG p (Nat.ne_of_gt (Fin.pos c.2))
    have hmax : ∀ c : (S : V) × Fin (G.mult R p S),
        (ch c.1 c.2).pathStat γ ≤ G.maxDerivationCharge γ c.1 := fun c =>
      have := hfin c
      pathStat_le_maxDerivationCharge γ _
    have hsumeq := sum_refs_maxDerivationCharge γ p
    have hbell := prodCharge_le_maxDerivationCharge hG γ p
    have hge := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hmax c
    rw [Derivation.pathStat_node, Derivation.uses_node]
    simp only [Multiset.mem_cons, Multiset.mem_sum, Finset.mem_univ, true_and,
      forall_eq_or_imp]
    constructor
    · intro h
      refine ⟨(mem_dearestMask γ p).2 (by rw [IsDearestProduction]; linarith),
        fun u ⟨c, hc⟩ => ?_⟩
      have := hfin c
      refine (ih c.1 c.2).1 ?_ u hc
      have hsum0 : ∑ c : (S : V) × Fin (G.mult R p S),
          (G.maxDerivationCharge γ c.1 - (ch c.1 c.2).pathStat γ) = 0 := by
        rw [Finset.sum_sub_distrib]
        linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sub_nonneg.2 (hmax c)).1
        hsum0 c (Finset.mem_univ _)
      linarith
    · rintro ⟨hA', hall⟩
      have hA : G.maxDerivationCharge γ R = _ := (mem_dearestMask γ p).1 hA'
      have hch : ∀ c : (S : V) × Fin (G.mult R p S),
          (ch c.1 c.2).pathStat γ = G.maxDerivationCharge γ c.1 := fun c =>
        have := hfin c
        (ih c.1 c.2).2 fun u hu => hall u ⟨c, hu⟩
      rw [Finset.sum_congr rfl fun c _ => hch c, hsumeq, hA]

/-- **Some production is dearest**: on a productive skeleton, at a rule `R` with finitely many
derivations, `Γ_max(R) = γ(p) + Σ_S c_p(S)·Γ_max(S)` for some production `p` of `R`. With the
recursion bound, `Γ_max(R)` is the maximum of the right side over the productions of `R`. -/
theorem exists_isDearestProduction (hG : G.Productive) (γ : G.ProdFun) (R : V)
    [Finite (G.Derivation R)] : ∃ p, G.IsDearestProduction γ R p := by
  have := G.nonempty_derivation_of_isProductive (hG R)
  obtain ⟨τ, hτ⟩ := exists_pathStat_eq_maxDerivationCharge γ R
  have h := (pathStat_eq_maxDerivationCharge_iff hG γ τ).1 hτ
  cases τ with
  | node p ch =>
    refine ⟨p, (mem_dearestMask γ p).1 (h ⟨R, p⟩ ?_)⟩
    rw [Derivation.uses_node]
    exact Multiset.mem_cons_self _ _

end Skeleton

end PricedGrammars
