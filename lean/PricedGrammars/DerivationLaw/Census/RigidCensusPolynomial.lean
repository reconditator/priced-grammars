/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
import PricedGrammars.DerivationLaw.Census.GradedMass
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount

/-!
# A rigid reach counts derivations polynomially

A cyclic component is **rigid** when it is linear, every one of its rules carries exactly one
staying production, and every rule outside the component referenced by a stay has exactly one
complete derivation. Then the part of a derivation that lives inside the component is a chain with
no choices in it: at each turn the staying production is forced, the derivations hung off the
chain are forced, and the only freedom is how many turns are taken and which production ends
the chain. So a derivation of a rule whose reach has only rigid cyclic components is described by
one turn count and one production choice at each node of the condensation tree below it — and
that tree has at most `Σ_{j ≤ L} b^j` nodes, `L` the condensation height and `b` the largest
total number of references.

That count is what this file proves, in the cumulative form the census needs: the derivations
of size at most `n` number at most `(d·(n+1))^K`, `d` the largest out-degree and `K` the node
count of the condensation tree.

## Main definitions

* `RigidCensusPolynomial.offspringExponent` — `Σ_{j ≤ h} b^j`, the number of nodes of a `b`-ary
  tree of height `h`.

## Main results

* `RigidCensusPolynomial.sizeCount_le_step` — **the step**: on a productive skeleton, at a rule of a
  rigid reach, the cumulative count is at most the turn budget `n + 1` times the out-degree times a
  bound `B ≥ 1` at the rules strictly below raised to the largest total number of references.
* `RigidCensusPolynomial.sizeCount_le_pow` — **the count**: on a productive skeleton, a rule of a
  rigid reach has at most `(d·(n+1))^{K(rank)}` derivations of size at most `n`.
* `RigidCensusPolynomial.census_le_pow` — on a productive skeleton with a rigid reach, the census of
  the start at size `n` is at most `d^K·(n+1)^K` with `K` read at the condensation height.
* `RigidCensusPolynomial.censusGrowth_le_zero` — hence the census does not grow exponentially.

## Modeling decisions

* **Rigidity is used through its three consequences and nothing else.** Linearity caps the stay
  multiplicity, the uniqueness of the stay makes every other production an exit, and the
  uniqueness of the derivations of the rules a stay references makes the off-chain derivations
  forced. No further structure of a rigid component — that it is a single directed cycle, say — is
  assumed or proved.
* **The chain is unwound by an induction on the size budget.** Rather than name the chain of a
  component, the estimate at budget `m + 1` is reduced to the estimate at budget `m` at the rule the
  stay references, which lies in the same component. That is what makes the turn budget appear as a
  single factor `n + 1`.
* **The exponent is the crude global one.** The out-degree and the number of references are the
  largest of the whole skeleton, and the condensation height is the height of the whole
  skeleton, not of the reach of the start.

## Scope

* The estimate is an upper bound only. Nothing is claimed about a matching lower bound, nor
  about the true order of growth of the census on a rigid reach.
* Rigidity is assumed of every cyclic component the start reaches. Nothing is proved under rigidity
  of some components and not others.
* Productivity enters only to supply a derivation at every rule, which is what fills the references
  the chain does not use. No use is made of it beyond that.

## Tags

skeleton, rigid component, condensation, census, polynomial growth, counting
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace RigidCensusPolynomial

open Condensation DerivationSizeCount

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The **node count of a condensation tree**: a tree of height `h` branching `b` ways has
`Σ_{j ≤ h} b^j` nodes. -/
def offspringExponent (b h : ℕ) : ℕ := ∑ j ∈ Finset.range (h + 1), b ^ j

/-- The node count of a tree of height `h + 1`: the root together with `b` trees of height
`h`. -/
theorem offspringExponent_succ (b h : ℕ) :
    offspringExponent b (h + 1) = 1 + b * offspringExponent b h := by
  unfold offspringExponent
  rw [Finset.sum_range_succ' (fun j => b ^ j) (h + 1), Finset.mul_sum]
  simp [pow_succ, mul_comm, Nat.add_comm]

/-- The node count is monotone in the height. -/
theorem offspringExponent_mono (b : ℕ) {h k : ℕ} (h' : h ≤ k) :
    offspringExponent b h ≤ offspringExponent b k := by
  have hsub : Finset.range (h + 1) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  unfold offspringExponent
  exact Finset.sum_le_sum_of_subset hsub

/-! ### The step -/

/-- **The step estimate.** At a rule of the reach the derivations of size at most `n` number at most
the turn budget times the out-degree times a bound at the rules strictly below raised to the largest
total number of references. Here `G` is productive, every cyclic component met by the reach of `s`
is rigid and the bound `B` is at least one. -/
theorem sizeCount_le_step (hprod : G.Productive) {s R : V}
    (hR : R ∈ downClosure G s)
    (hrig : ∀ C ∈ cycComponents G, (∃ T ∈ C, T ∈ downClosure G s) → IsRigid G C)
    {n B : ℕ} (hB : 1 ≤ B)
    (hbelow : ∀ S, StrictlyBelow G S R → sizeCount G S n ≤ B) :
    sizeCount G R n ≤ (n + 1) * (G.maxDeg * B ^ G.maxMult) := by
  classical
  by_cases hac : IsAcyclicComponent G R
  · have hch : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → sizeCount G S n ≤ B := by
      intro p S hpS
      refine hbelow S (strictlyBelow_of_mult_ne_zero G (mem_component_self G R) hpS ?_)
      intro hmem
      rw [hac.1, Finset.mem_singleton] at hmem
      subst hmem
      exact hac.2 ⟨p, hpS⟩
    calc sizeCount G R n ≤ G.n R * B ^ G.maxMult := sizeCount_le_offspringBound G hB hch
      _ ≤ G.maxDeg * B ^ G.maxMult := Nat.mul_le_mul_right _ (G.n_le_maxDeg R)
      _ ≤ (n + 1) * (G.maxDeg * B ^ G.maxMult) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  · have habs : G.Absorbing := G.absorbing_iff_productive.mpr hprod
    set fill : ∀ U : V, G.Derivation U := fun U => (habs U).some with hfill
    have hrigid : IsRigid G (component G R) :=
      hrig _ ((mem_cycComponents G _).mpr ⟨R, hac, rfl⟩) ⟨R, mem_component_self G R, hR⟩
    suffices H : ∀ m, m ≤ n → ∀ R' ∈ component G R,
        sizeCount G R' m ≤ (m + 1) * (G.maxDeg * B ^ G.maxMult) from
      H n le_rfl R (mem_component_self G R)
    intro m
    induction m with
    | zero =>
        intro _ R' _
        rw [sizeCount_zero G]
        exact Nat.zero_le _
    | succ m ih =>
        intro hmn R' hR'
        have hcomp : component G R' = component G R := component_eq_of_mem G hR'
        obtain ⟨p₀, hp₀stay, hp₀uniq⟩ := hrigid.2.2.1 R' hR'
        have hlin : IsLinearComponent G R' := hrigid.2.1 R' hR'
        obtain ⟨S₀, hS₀mem, hS₀ne⟩ := hp₀stay
        -- the stay multiplicity of the stay is exactly one
        have hstay1 : stayMult G R' p₀ ≤ 1 := hlin.2 R' (mem_component_self G R') p₀
        have hmul1 : G.mult R' p₀ S₀ = 1 := by
          have : G.mult R' p₀ S₀ ≤ stayMult G R' p₀ :=
            Finset.single_le_sum (f := fun S => G.mult R' p₀ S) (fun _ _ => Nat.zero_le _) hS₀mem
          omega
        have hzero : ∀ S ∈ component G R', S ≠ S₀ → G.mult R' p₀ S = 0 := by
          intro S hS hne
          have hpair : ({S₀, S} : Finset V) ⊆ component G R' := by
            intro T hT
            rcases Finset.mem_insert.mp hT with rfl | hT'
            · exact hS₀mem
            · rw [Finset.mem_singleton] at hT'; exact hT' ▸ hS
          have := Finset.sum_le_sum_of_subset (f := fun S => G.mult R' p₀ S) hpair
          rw [Finset.sum_insert (by simpa using fun h => hne h.symm), Finset.sum_singleton] at this
          have hsm : stayMult G R' p₀ = ∑ S ∈ component G R', G.mult R' p₀ S := rfl
          omega
        -- the reference inside the component
        have href : (0 : ℕ) < G.mult R' p₀ S₀ := by omega
        set A : Set (G.Derivation R') :=
          Set.range (fun τ' : {τ' : G.Derivation S₀ // nodeCount τ' ≤ m} =>
            DerivationCount.graft p₀ τ'.1 fill) with hA
        set E : Finset (G.Production R') := Finset.univ.erase p₀ with hE
        have hcover : ∀ p : G.Production R', p ∉ E →
            ∀ ch : ∀ U, Fin (G.mult R' p U) → G.Derivation U,
              nodeCount (Skeleton.Derivation.node p ch) ≤ m + 1 →
                Skeleton.Derivation.node p ch ∈ A := by
          intro p hp ch hn
          have hpp : p = p₀ := by
            by_contra hne
            exact hp (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩)
          subst hpp
          have hchild : nodeCount (ch S₀ ⟨0, href⟩) ≤ m := by
            have := nodeCount_child_lt p ch S₀ ⟨0, href⟩
            omega
          refine ⟨⟨ch S₀ ⟨0, href⟩, hchild⟩, ?_⟩
          unfold DerivationCount.graft
          dsimp only
          congr 1
          funext U i
          by_cases hUi : U = S₀ ∧ i.val = 0
          · obtain ⟨rfl, hi⟩ := hUi
            rw [dif_pos (And.intro rfl hi)]
            simp only [cast_eq]
            exact congrArg _ (Fin.ext hi.symm)
          · rw [dif_neg hUi]
            have hmne : G.mult R' p U ≠ 0 := (Fin.pos i).ne'
            have hUS : U ≠ S₀ := by
              rintro rfl
              exact hUi ⟨rfl, by have := i.isLt; omega⟩
            have hUnot : U ∉ component G R' := fun hmem => hmne (hzero U hmem hUS)
            obtain ⟨hu⟩ := hrigid.2.2.2 R' hR' p ⟨S₀, hS₀mem, hS₀ne⟩ U (hcomp ▸ hUnot) hmne
            exact (hu.uniq (fill U)).trans (hu.uniq (ch U i)).symm
        have hEcard : E.card ≤ G.maxDeg :=
          le_trans (le_trans (Finset.card_le_card (Finset.subset_univ E))
            (le_of_eq (Finset.card_univ))) (G.n_le_maxDeg R')
        have hEbound : ∀ q ∈ E, ∀ S : V, G.mult R' q S ≠ 0 → sizeCount G S (m + 1) ≤ B := by
          intro q hq S hqS
          have hqne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
          have hnotstay : ¬ IsStay G R' q := fun hst => hqne (hp₀uniq q hst)
          have hSnot : S ∉ component G R' := by
            intro hmem
            exact hnotstay ⟨S, hmem, hqS⟩
          have hsb : StrictlyBelow G S R' :=
            strictlyBelow_of_mult_ne_zero G (mem_component_self G R') hqS hSnot
          have hsbR : StrictlyBelow G S R := (strictlyBelow_iff_of_mem_component G hR' S).mp hsb
          exact le_trans (sizeCount_mono G S hmn) (hbelow S hsbR)
        have hsub := subset_union_range_decode (m + 1) E A hcover
        have hAcard : A.ncard ≤ sizeCount G S₀ m := by
          rw [hA, sizeCount, ← Set.image_univ]
          exact le_trans (Set.ncard_image_le Set.finite_univ)
            (le_of_eq (Set.ncard_univ _))
        calc sizeCount G R' (m + 1)
            ≤ (A ∪ Set.range (decode G R' (m + 1) E)).ncard :=
              Set.ncard_le_ncard hsub ((Set.finite_range _).union (Set.finite_range _))
          _ ≤ A.ncard + (Set.range (decode G R' (m + 1) E)).ncard :=
              Set.ncard_union_le _ _
          _ ≤ sizeCount G S₀ m + E.card * B ^ G.maxMult :=
              Nat.add_le_add hAcard (ncard_range_decode_le G E hB hEbound)
          _ ≤ (m + 1) * (G.maxDeg * B ^ G.maxMult) + G.maxDeg * B ^ G.maxMult :=
              Nat.add_le_add (ih (Nat.le_of_succ_le hmn) S₀ (hcomp ▸ hS₀mem))
                (Nat.mul_le_mul_right _ hEcard)
          _ = (m + 1 + 1) * (G.maxDeg * B ^ G.maxMult) := by ring

/-! ### The count -/

/-- **The count.** On a reach whose cyclic components are all rigid, a rule has at most
`(d·(n+1))^{K}` derivations of size at most `n`, with `K` the node count of a condensation tree of
the rule's own condensation rank. Here `G` is productive. -/
theorem sizeCount_le_pow (hprod : G.Productive) {s : V}
    (hrig : ∀ C ∈ cycComponents G, (∃ T ∈ C, T ∈ downClosure G s) → IsRigid G C)
    (n : ℕ) (R : V) (hR : R ∈ downClosure G s) :
    sizeCount G R n ≤ (G.maxDeg * (n + 1)) ^ offspringExponent G.maxMult (componentRank G R) := by
  classical
  have hD : 1 ≤ G.maxDeg * (n + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := one_le_maxDeg (G := G) s; omega)
      (Nat.succ_ne_zero n))
  suffices H : ∀ h : ℕ, ∀ T : V, componentRank G T ≤ h → T ∈ downClosure G s →
      sizeCount G T n ≤ (G.maxDeg * (n + 1)) ^ offspringExponent G.maxMult h by
    exact H (componentRank G R) R le_rfl hR
  intro h
  induction h with
  | zero =>
      intro T hrank hT
      have hnone : ∀ S, ¬ StrictlyBelow G S T := by
        intro S hS
        have := componentRank_lt_of_strictlyBelow G hS
        omega
      refine le_trans (sizeCount_le_step hprod hT hrig (B := 1) le_rfl
        (fun S hS => absurd hS (hnone S))) (le_of_eq ?_)
      rw [offspringExponent]
      simp [mul_comm]
  | succ h ih =>
      intro T hrank hT
      have hB1 : 1 ≤ (G.maxDeg * (n + 1)) ^ offspringExponent G.maxMult h :=
        Nat.one_le_pow _ _ (by omega)
      have hbelow : ∀ S, StrictlyBelow G S T →
          sizeCount G S n ≤ (G.maxDeg * (n + 1)) ^ offspringExponent G.maxMult h := by
        intro S hS
        have hrk := componentRank_lt_of_strictlyBelow G hS
        refine ih S (by omega) ((mem_downClosure G s S).mpr ?_)
        rcases (mem_downClosure G s T).mp hT with rfl | hreach
        · exact Or.inr hS.1
        · exact Or.inr (hreach.trans hS.1)
      refine le_trans (sizeCount_le_step hprod hT hrig hB1 hbelow) (le_of_eq ?_)
      rw [offspringExponent_succ]
      ring

/-- **The census on a rigid reach is polynomial.** Here `G` is productive. -/
theorem census_le_pow (hprod : G.Productive) (Q : G.ProdFun) {s : V}
    (hrig : ∀ C ∈ cycComponents G, (∃ T ∈ C, T ∈ downClosure G s) → IsRigid G C) (n : ℕ) :
    G.census Q s n
      ≤ (G.maxDeg : ℝ≥0∞) ^ (∑ j ∈ Finset.range (condensationHeight G + 1), G.maxMult ^ j)
        * ((n : ℝ≥0∞) + 1) ^ (∑ j ∈ Finset.range (condensationHeight G + 1), G.maxMult ^ j) := by
  have hs : s ∈ downClosure G s := (mem_downClosure G s s).mpr (Or.inl rfl)
  have hD : 1 ≤ G.maxDeg * (n + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := one_le_maxDeg (G := G) s; omega)
      (Nat.succ_ne_zero n))
  have hcount : sizeCount G s n
      ≤ (G.maxDeg * (n + 1)) ^ offspringExponent G.maxMult (condensationHeight G) :=
    le_trans (sizeCount_le_pow hprod hrig n s hs)
      (Nat.pow_le_pow_right hD (offspringExponent_mono _ (componentRank_le_condensationHeight G s)))
  refine le_trans (census_le_sizeCount G Q s n) ?_
  have : ((sizeCount G s n : ℕ) : ℝ≥0∞)
      ≤ (((G.maxDeg * (n + 1)) ^ offspringExponent G.maxMult (condensationHeight G) : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr hcount
  refine le_trans this (le_of_eq ?_)
  rw [offspringExponent]
  push_cast
  rw [mul_pow]

/-- **A rigid reach does not grow the census exponentially.** Here `G` is productive. -/
theorem censusGrowth_le_zero (hprod : G.Productive) (Q : G.ProdFun) {s : V}
    (hrig : ∀ C ∈ cycComponents G, (∃ T ∈ C, T ∈ downClosure G s) → IsRigid G C) :
    G.censusGrowth Q s ≤ 0 := by
  rw [G.censusGrowth_eq Q s, G.pressure_eq Q s 0]
  refine PolynomialExpGrowth.expGrowthSup_le_zero_of_le_poly
    (C := (G.maxDeg : ℝ≥0∞) ^ (∑ j ∈ Finset.range (condensationHeight G + 1), G.maxMult ^ j))
    (ENNReal.pow_ne_top (by simp))
    (∑ j ∈ Finset.range (condensationHeight G + 1), G.maxMult ^ j) (fun n => ?_)
  rw [← G.census_eq Q s n]
  exact census_le_pow hprod Q hrig n

end RigidCensusPolynomial

end PricedGrammars
