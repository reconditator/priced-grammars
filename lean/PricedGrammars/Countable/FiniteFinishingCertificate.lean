/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.SingleVectorCertificate
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.NonnegKernel.ExcessiveIrreducible
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.FiniteRuleFinishing

/-!
# At finitely many rules finishing has a complete compact single-vector certificate

On a productive skeleton with finitely many rules and finitely many productions at every rule, a
strictly positive law finishes exactly when one vector `y : V → [0, ∞]` meets, at every rule `R`, a
closed condition reading the row of `R` and the coordinates of `y` on the component `C(R)`: `y ≤ 1`
on `C(R)`, `y = 1` somewhere on `C(R)`, and `Σ_{S ∈ C(R)} M_Q(R, S)·y(S) ≤ y(R)`. The normalisation
"at most one, and one somewhere on the component" makes the value space compact and keeps `y`
away from zero: on a cyclic component the superharmonic `y` is then positive by irreducibility,
which is the component's local rate at most one. Hence among the strictly positive laws the
finishing laws are closed under entrywise limits.

## Main definitions

* `CountableSkeleton.finishingCertificateCondition` — the closed condition at a rule.

## Main results

* `CountableSkeleton.isClosed_finishingCertificateCondition` — the condition is closed, at
  finitely many rules and finitely many productions at every rule.
* `CountableSkeleton.isFinishing_iff_mem_singleVectorCertified` — finitely many rules, `G`
  productive, `Q` strictly positive: `Q` finishes iff it is certified.
* `CountableSkeleton.finishingCertificate_complete_and_relativelyClosed` — the three together:
  closed conditions, completeness and soundness on the strictly positive laws, and closedness of
  the finishing laws among the strictly positive laws under entrywise limits.

## Modeling decisions

* **The row is read through `min (Q(p|R)) 1`** and `y` through `min (y S) 1`, so that the
  condition is closed on all row functions; on a law, and under `y ≤ 1`, both clips are the
  identity.
* **Components** are the skeleton's (`CountableSkeleton.component`, mutual reach), so the
  coordinates read at a rule do not depend on the law.

## Scope

* Strict positivity cannot be dropped from the closedness statement: on one rule, strictly
  positive finishing laws tend to a law with a zero entry that does not finish
  (`CountableSkeleton.OneRuleFinishingWitness.isFinishing_not_closed_passRule`).
* Finitely many rules: at countably many rules finishing is not closed even among strictly
  positive laws (`CountableSkeleton.PassStopChainsWitness.isFinishing_not_closed`).
* Finitely many productions at every rule is used for the closedness of the condition only.

## Tags

countable skeleton, finite skeleton, finishing, certificate, superharmonic vector, component
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

variable (G) in
/-- **The finishing certificate condition at a rule `R`**, on a row `r` of `R` and the values `z`
of a vector on the component `C(R)`: `z ≤ 1`, `z = 1` somewhere, and
`Σ_{S ∈ C(R)} (Σ_p min(r_p, 1)·c_p(S))·min(z_S, 1) ≤ z_R`. -/
def finishingCertificateCondition (R : V) :
    Set ((G.Production R → ℝ≥0∞) × (G.component R → ℝ≥0∞)) :=
  {x | (∀ S, x.2 S ≤ 1) ∧ (∃ S, x.2 S = 1) ∧
    ∑' S : G.component R, (∑' p, min (x.1 p) 1 * (G.mult R p S : ℝ≥0∞)) * min (x.2 S) 1 ≤
      x.2 ⟨R, self_mem_component R⟩}

/-- **The finishing certificate condition is closed**, at finitely many rules and finitely many
productions at every rule. -/
theorem isClosed_finishingCertificateCondition [Finite V] (hrow : G.HasFiniteProductions) (R : V) :
    IsClosed (G.finishingCertificateCondition R) := by
  have := Fintype.ofFinite (G.component R)
  have := @Fintype.ofFinite _ (hrow R)
  change IsClosed ({x : (G.Production R → ℝ≥0∞) × (G.component R → ℝ≥0∞) | ∀ S, x.2 S ≤ 1} ∩
    ({x | ∃ S, x.2 S = 1} ∩ {x | ∑' S : G.component R,
      (∑' p, min (x.1 p) 1 * (G.mult R p S : ℝ≥0∞)) * min (x.2 S) 1 ≤
        x.2 ⟨R, self_mem_component R⟩}))
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_le
      ((continuous_apply S).comp continuous_snd) continuous_const
  · simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun S =>
      isClosed_eq ((continuous_apply S).comp continuous_snd) continuous_const
  · refine isClosed_le ?_ ((continuous_apply _).comp continuous_snd)
    simp only [tsum_fintype]
    refine continuous_finsetSum _ fun S _ => ?_
    have hinner : Continuous fun x : (G.Production R → ℝ≥0∞) × (G.component R → ℝ≥0∞) =>
        ∑ p, min (x.1 p) 1 * (G.mult R p S : ℝ≥0∞) :=
      continuous_finsetSum _ fun p _ => (ENNReal.continuous_mul_const (by simp)).comp
        (((continuous_apply p).comp continuous_fst).min continuous_const)
    refine hinner.ennreal_mul (((continuous_apply S).comp continuous_snd).min continuous_const)
      (fun x => Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)))
      (fun x => Or.inr (ne_top_of_le_ne_top (b := ∑ p, (G.mult R p S : ℝ≥0∞)) ?_ ?_))
    · exact ENNReal.sum_ne_top.mpr fun p _ => by simp
    · exact Finset.sum_le_sum fun p _ =>
        (mul_le_mul_left (min_le_right _ _) _).trans (by rw [one_mul])

theorem component_eq_of_mem {R S : V} (h : S ∈ G.component R) :
    G.component S = G.component R := by
  rw [mem_component_iff] at h
  ext T
  simp only [mem_component_iff]
  exact ⟨fun hT => ⟨h.1.trans hT.1, hT.2.trans h.2⟩,
    fun hT => ⟨h.2.trans hT.1, hT.2.trans h.1⟩⟩

theorem tsum_component_congr {R S : V} (h : S ∈ G.component R) (f : V → ℝ≥0∞) :
    ∑' T : G.component S, f T = ∑' T : G.component R, f T := by
  rw [tsum_subtype (G.component S) f, tsum_subtype (G.component R) f, component_eq_of_mem h]

/-- A normalised superharmonic vector on a set `C` of rules: at most one on `C`, one somewhere on
`C`, and `Σ_{T ∈ C} M_Q(S, T)·v(T) ≤ v(S)` at every `S ∈ C`. -/
def IsNormalisedSuperharmonicOn (Q : ∀ R, G.Production R → ℝ≥0∞) (C : Set V)
    (v : V → ℝ≥0∞) : Prop :=
  (∀ S ∈ C, v S ≤ 1) ∧ (∃ S ∈ C, v S = 1) ∧
    ∀ S ∈ C, ∑' T : C, G.meanMatrix Q S T * v T ≤ v S

theorem exists_isNormalisedSuperharmonicOn [Finite V] {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {o : V} (ho : G.localRate Q.rows o ≤ 1) :
    ∃ v, G.IsNormalisedSuperharmonicOn Q.rows (G.component o) v := by
  classical
  obtain ⟨y, hy0, hytop, hy⟩ := (localRate_le_one_iff_exists_restrict_smul_le hQ o).1 ho
  have := Fintype.ofFinite (G.component o)
  obtain ⟨S0, -, hmax⟩ := Finset.univ.exists_max_image y
    ⟨⟨o, self_mem_component o⟩, Finset.mem_univ _⟩
  let e : V → ℝ≥0∞ := fun T => if h : T ∈ G.component o then y ⟨T, h⟩ else 0
  have he : ∀ T : G.component o, e T = y T := fun T => by simp [e, T.2]
  refine ⟨fun T => e T / y S0, fun S hS => ?_, ⟨S0, S0.2, ?_⟩, fun S hS => ?_⟩
  · dsimp only
    rw [ENNReal.div_le_iff (hy0 S0).ne' (hytop S0), one_mul, he ⟨S, hS⟩]
    exact hmax _ (Finset.mem_univ _)
  · dsimp only
    rw [he S0]
    exact ENNReal.div_self (hy0 S0).ne' (hytop S0)
  · simp only [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right]
    refine mul_le_mul_left ?_ _
    have h := hy ⟨S, hS⟩
    rw [NonnegKernel.smul_apply] at h
    rw [he ⟨S, hS⟩]
    simpa only [he, NonnegKernel.restrict_apply] using h

/-- **On a finite skeleton a strictly positive law finishes iff it is certified**: at finitely many
rules and a productive skeleton, `Q` finishes exactly when one vector `y : V → [0, ∞]` meets
`finishingCertificateCondition` at every rule. -/
theorem isFinishing_iff_mem_singleVectorCertified [Finite V] (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) :
    G.IsFinishing Q.rows ↔
      Q.rows ∈ G.singleVectorCertified G.component G.finishingCertificateCondition := by
  classical
  have hrow1 : ∀ R p, min (Q.rows R p) 1 = Q.rows R p := fun R p =>
    min_eq_left ((ENNReal.le_tsum p).trans (Q.tsum_rows R).le)
  rw [isFinishing_iff_forall_localRate_le_one hG hQ]
  constructor
  · intro hloc
    let ψ : Set V → V → ℝ≥0∞ := fun C =>
      if h : ∃ v, G.IsNormalisedSuperharmonicOn Q.rows C v then h.choose else 0
    have hψ : ∀ R, G.IsNormalisedSuperharmonicOn Q.rows (G.component R) (ψ (G.component R)) :=
      fun R => by
        have h : ∃ v, G.IsNormalisedSuperharmonicOn Q.rows (G.component R) v :=
          exists_isNormalisedSuperharmonicOn hQ (hloc R)
        simp only [ψ, dif_pos h]
        exact h.choose_spec
    refine ⟨fun S => ψ (G.component S) S, fun R => ?_⟩
    have hz : ∀ T : G.component R, ψ (G.component T) T = ψ (G.component R) T := fun T => by
      rw [component_eq_of_mem T.2]
    obtain ⟨h1, ⟨S1, hS1, hS1'⟩, h3⟩ := hψ R
    refine ⟨fun T => by dsimp only; rw [hz]; exact h1 T T.2,
      ⟨⟨S1, hS1⟩, by dsimp only; rw [hz ⟨S1, hS1⟩]; exact hS1'⟩, ?_⟩
    dsimp only
    simp only [hz, hrow1]
    have hmin : ∀ T : G.component R, min (ψ (G.component R) T) 1 = ψ (G.component R) T :=
      fun T => min_eq_left (h1 T T.2)
    simp only [hmin]
    simpa only [meanMatrix_apply] using h3 R (self_mem_component R)
  · rintro ⟨y, hy⟩ R
    rw [localRate_le_one_iff_exists_restrict_smul_le hQ R]
    have hsup : ∀ S ∈ G.component R,
        ∑' T : G.component R, G.meanMatrix Q.rows S T * y T ≤ y S := fun S hS => by
      obtain ⟨h1, -, h3⟩ := hy S
      dsimp only at h1 h3
      have hmin : ∀ T : G.component S, min (y T) 1 = y T := fun T => min_eq_left (h1 T)
      simp only [hrow1, hmin] at h3
      rw [← tsum_component_congr hS (fun T => G.meanMatrix Q.rows S T * y T)]
      simpa only [meanMatrix_apply] using h3
    by_cases hcyc : Relation.TransGen G.Refs R R
    · have hirr := isIrreducible_restrict_component hQ hcyc
      obtain ⟨h1, ⟨S1, hS1⟩, -⟩ := hy R
      dsimp only at h1 hS1
      have hexc : ((G.meanMatrix Q.rows).restrict (G.component R)).IsExcessive
          (fun S => y S) := fun S => by
        rw [NonnegKernel.smul_apply]
        simpa only [NonnegKernel.restrict_apply] using hsup S S.2
      refine ⟨fun S => y S, fun S => pos_iff_ne_zero.mpr fun h0 => ?_,
        fun S => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 S), hexc⟩
      have := congrFun (hirr.eq_zero_of_isExcessive hexc h0) S1
      simp only [Pi.zero_apply] at this
      rw [this] at hS1
      exact zero_ne_one hS1
    · refine ⟨fun _ => 1, fun _ => one_pos, fun _ => ENNReal.one_ne_top, fun S => ?_⟩
      rw [NonnegKernel.smul_apply]
      refine le_of_eq_of_le (ENNReal.tsum_eq_zero.mpr fun T => ?_) bot_le
      rw [NonnegKernel.restrict_apply, mul_one, meanMatrix_apply]
      refine ENNReal.tsum_eq_zero.mpr fun p => ?_
      by_contra hne
      have hb : G.mult S p T ≠ 0 := fun h => hne (by simp [h])
      have hS := (mem_component_iff.mp S.2)
      have hT := (mem_component_iff.mp T.2)
      exact hcyc (Relation.TransGen.trans_right hS.1 (Relation.TransGen.head' ⟨p, hb⟩ hT.2))

/-- **Finishing at finitely many rules: a complete compact certificate, and relative
closedness.** On a productive skeleton with finitely many rules and finitely many productions at
every rule: the conditions `finishingCertificateCondition` are closed; a strictly positive law
finishes iff a single vector `y : V → [0, ∞]` meets them at every rule; and an entrywise limit,
along any nontrivial filter, of strictly positive finishing laws that is itself strictly positive
finishes. -/
theorem finishingCertificate_complete_and_relativelyClosed [Finite V] (hrow :
    G.HasFiniteProductions)
    (hG : G.Productive) :
    (∀ R, IsClosed (G.finishingCertificateCondition R)) ∧
    (∀ Q : G.ProperLaw, IsPositiveLaw Q →
      (G.IsFinishing Q.rows ↔
        Q.rows ∈ G.singleVectorCertified G.component G.finishingCertificateCondition)) ∧
    ∀ {β : Type*} {l : Filter β} [l.NeBot] {Qt : β → G.ProperLaw} {Q : G.ProperLaw},
      (∀ R p, Tendsto (fun t => (Qt t).rows R p) l (𝓝 (Q.rows R p))) →
      (∀ᶠ t in l, IsPositiveLaw (Qt t) ∧ G.IsFinishing (Qt t).rows) →
      IsPositiveLaw Q → G.IsFinishing Q.rows := by
  refine ⟨isClosed_finishingCertificateCondition hrow,
    fun Q hQ => isFinishing_iff_mem_singleVectorCertified hG hQ,
    fun hconv hQt hQ => ?_⟩
  refine (isFinishing_iff_mem_singleVectorCertified hG hQ).2
    (ProperLaw.mem_singleVectorCertified_of_tendsto
      (isClosed_finishingCertificateCondition hrow) hconv ?_)
  filter_upwards [hQt] with t ht
  exact (isFinishing_iff_mem_singleVectorCertified hG ht.1).1 ht.2

end CountableSkeleton

end PricedGrammars

end
