/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairChart
public import PricedGrammars.Countable.RecursiveMarkovChainReturnTable
import PricedGrammars.Countable.RecursiveMarkovChainNoReturn

/-!
# The visits of a chain that returns with probability one

Let a recursive Markov chain return with probability one from every vertex. Then the visits of a run
are counted on the vertices alone: the expected charge of the run is the potential of the charge of
a visit under the matrix of the visits. In the other direction, at a charge with a floor, a
super-solution `u` of the chain's system of equations and a finite function `y` with
`d + M_u y ≤ y`, where `d` is the charge of a visit and `M_u` the matrix of the visits at `u`,
certify that the chain returns with probability one from every vertex at finite expected charge.

## Main definitions

* `RecursiveMarkovChain.IsUnitReturnTable` — a return table whose rows sum to one.
* `RecursiveMarkovChain.outletSum` — a function on the returnable pairs, multiplied by a
  table and summed over the outlets.
* `RecursiveMarkovChain.IsReturnSupersolution` — a super-solution of the system of the return
  probabilities.

## Main results

* `RecursiveMarkovChain.returningCharge_eq_potential` — the expected charge of a chain that returns
  with probability one from every vertex is the potential of the charge of a visit, at every charge.
* `RecursiveMarkovChain.returns_of_certificate` — at a charge with a floor, a super-solution `u` and
  a finite `y` with `d + M_u y ≤ y` certify that the chain returns with probability one, with `u` an
  upper bound of the return probabilities and `y` an upper bound of the expected charge.
* `RecursiveMarkovChain.returns_finite_iff_exists_certificate` — at a charge with a floor, such a
  pair with `u` finite exists iff the chain returns with probability one at finite expected charge
  from every vertex.
* `RecursiveMarkovChain.IsUnitReturnTable.eq_returnProb_iff` — a unit return table is the table of
  the return probabilities iff the chain returns with probability one from every vertex.
* `RecursiveMarkovChain.IsUnitReturnTable.not_returns_of_ne` — a chain with two different unit
  return tables does not return with probability one from every vertex.

## Modeling decisions

* A certificate asks for no support clause and no unit rows, and it certifies a finite expected
  charge, not only return with probability one.
* Values are in `[0, ∞]`; finiteness of `y` is a hypothesis.

## Scope

The vertices are countable; a routine may have any number of outlets. A chain that returns with
probability one from every vertex with an infinite expected charge from one of them has, at a charge
with a floor, no certificate (`RecursiveMarkovChain.returns_of_certificate`).

## References

* T. Winkler, J.-P. Katoen, On certificates, expected runtimes, and termination in probabilistic
  pushdown automata, LICS 2023: certificates of this kind for probabilistic pushdown automata.

## Tags

recursive Markov chain, return with probability one, matrix of the visits, expected charge,
certificate, super-solution
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

variable (𝔠) in
/-- A **unit return table**: a return table whose rows, summed over the outlets, are one at every
vertex. -/
structure IsUnitReturnTable (t : V → V → ℝ≥0∞) : Prop extends 𝔠.IsReturnTable t where
  /-- Every row sums to one. -/
  tsum_eq : ∀ v, ∑' x, t v x = 1

omit [Countable V] in
theorem IsUnitReturnTable.ne_top {t : V → V → ℝ≥0∞} (ht : 𝔠.IsUnitReturnTable t) (v x : V) :
    t v x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum x).trans_eq (ht.tsum_eq v))

/-- A unit return table is the table of the return probabilities exactly when the chain returns with
probability one from every vertex. -/
theorem IsUnitReturnTable.eq_returnProb_iff {t : V → V → ℝ≥0∞} (ht : 𝔠.IsUnitReturnTable t) :
    t = 𝔠.returnProb ↔ ∀ v, ∑' x, 𝔠.returnProb v x = 1 := by
  refine ⟨fun h v => h ▸ ht.tsum_eq v, fun h => ?_⟩
  funext v x
  refine le_antisymm ?_ (ht.returnProb_le v x)
  by_contra hlt
  push Not at hlt
  have := ENNReal.tsum_lt_tsum (by rw [h]; exact ENNReal.one_ne_top)
    (fun y => ht.returnProb_le v y) hlt
  rw [h, ht.tsum_eq] at this
  exact lt_irrefl _ this

/-- The return probabilities of a chain that returns with probability one from every vertex are a
unit return table. -/
theorem isUnitReturnTable_returnProb (h : ∀ v, ∑' x, 𝔠.returnProb v x = 1) :
    𝔠.IsUnitReturnTable 𝔠.returnProb := ⟨𝔠.isReturnTable_returnProb, h⟩

/-- **A chain with two unit return tables does not return with probability one**: the return
probabilities of a chain that returns with probability one from every vertex are its only unit
return table. -/
theorem IsUnitReturnTable.not_returns_of_ne {V : Type*} {Rt : Type*} [Countable V]
    {𝔠 : RecursiveMarkovChain V Rt} {t u : V → V → ℝ≥0∞} (ht : 𝔠.IsUnitReturnTable t)
    (hu : 𝔠.IsUnitReturnTable u) (h : t ≠ u) : ¬∀ v, ∑' x, 𝔠.returnProb v x = 1 :=
  fun h1 => h ((ht.eq_returnProb_iff.2 h1).trans (hu.eq_returnProb_iff.2 h1).symm)

/-! ### Summing over the outlets -/

section Lump

variable {t : V → V → ℝ≥0∞}

open scoped Classical in
/-- The entry `t v x` of a table at the returnable pair `(v, x)`, read at the vertex `v`; zero at
the pairs of the other vertices. -/
def pairWeight (t : V → V → ℝ≥0∞) (v : V) (r : 𝔠.ReturnPair) : ℝ≥0∞ :=
  if r.1.1 = v then t v r.1.2 else 0

/-- A function on the returnable pairs **summed over the outlets**: the sum of `t v x` times its
value at `(v, x)` over the outlets `x` returnable from `v`. -/
def outletSum (t : V → V → ℝ≥0∞) (f : 𝔠.ReturnPair → ℝ≥0∞) (v : V) : ℝ≥0∞ :=
  ∑' r, pairWeight t v r * f r

omit [Countable V] in
theorem outletSum_eq (f : 𝔠.ReturnPair → ℝ≥0∞) (v : V) :
    outletSum t f v = ∑' x : {x // 𝔠.CanReturnBy v x}, t v x.1 * f ⟨(v, x.1), x.2⟩ := by
  classical
  unfold outletSum
  let e : {x // 𝔠.CanReturnBy v x} → 𝔠.ReturnPair := fun x => ⟨(v, x.1), x.2⟩
  have he : Function.Injective e := fun x y h => Subtype.ext (congrArg (fun r => r.1.2) h)
  rw [← he.tsum_eq]
  · exact tsum_congr fun x => by simp [pairWeight, e]
  · rintro ⟨⟨w, x⟩, hx⟩ hr
    have h1 := (mul_ne_zero_iff.1 (Function.mem_support.1 hr)).1
    unfold pairWeight at h1
    have hw : w = v := by by_contra hne; exact h1 (if_neg hne)
    subst hw
    exact ⟨⟨x, hx⟩, rfl⟩

omit [Countable V] in
theorem outletSum_eq_tsum {f : 𝔠.ReturnPair → ℝ≥0∞} {v : V} {g : V → ℝ≥0∞}
    (hg : ∀ x, g x ≠ 0 → 𝔠.CanReturnBy v x)
    (hfg : ∀ x (hx : 𝔠.CanReturnBy v x), t v x * f ⟨(v, x), hx⟩ = g x) :
    outletSum t f v = ∑' x, g x := by
  rw [outletSum_eq, tsum_congr fun x : {x // 𝔠.CanReturnBy v x} => hfg x.1 x.2]
  exact tsum_subtype_eq_of_support_subset (f := g) (s := {x | 𝔠.CanReturnBy v x}) hg

omit [Countable V] in
theorem sum_mult_ordinary {v w x : V} (hv : 𝔠.kind v = .ordinary) (f : V × V → ℝ≥0∞) :
    ((𝔠.returnMult v x (some w)).sum fun q k => k * f q) = f (w, x) := by
  rw [returnMult_ordinary hv, Finsupp.sum_single_index] <;> simp

omit [Countable V] in
theorem sum_mult_call {c y x : V} (hc : 𝔠.kind c = .call) (f : V × V → ℝ≥0∞) :
    ((𝔠.returnMult c x (some y)).sum fun q k => k * f q) =
      f (𝔠.inlet c, y) + f (𝔠.returnVertex c y, x) := by
  classical
  rw [returnMult_call hc, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

/-- The affine map of a charge and a function on the returnable pairs, summed over the
productions. -/
theorem affine_apply (Q : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞)
    (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0) (f : V × V → ℝ≥0∞) (r : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.chargePerNode γ Q r +
        (𝔠.returnPairSkeleton.meanMatrix Q • fun q => f q.1) r =
      ∑' p, Q r p * (γ r p + (𝔠.returnMult r.1.1 r.1.2 p.1).sum fun q k => k * f q) := by
  classical
  rw [NonnegKernel.smul_apply, chargePerNode_apply]
  have h1 : ∑' q, 𝔠.returnPairSkeleton.meanMatrix Q r q * f q.1 =
      ∑' p, Q r p * ∑' q : 𝔠.ReturnPair, (𝔠.returnPairSkeleton.mult r p q : ℝ≥0∞) * f q.1 :=
    ENNReal.tsum_tsum_mul_assoc (Q r) (fun p q => (𝔠.returnPairSkeleton.mult r p q : ℝ≥0∞))
      fun q => f q.1
  rw [h1, ← ENNReal.tsum_add]
  refine tsum_congr fun p => ?_
  rw [mul_add]
  congr 2
  have h2 : (𝔠.returnMult r.1.1 r.1.2 p.1).sum (fun q k => (k : ℝ≥0∞) * f q) =
      (𝔠.returnPairSkeleton.mult r p).sum fun q k => (k : ℝ≥0∞) * f q.1 := by
    have h3 := Finsupp.sum_subtypeDomain_index (p := fun q : V × V => 𝔠.CanReturnBy q.1 q.2)
      (v := 𝔠.returnMult r.1.1 r.1.2 p.1) (h := fun q (k : ℕ) => (k : ℝ≥0∞) * f q)
      fun q hq => p.2.canReturnBy (Finsupp.mem_support_iff.1 hq)
    exact h3.symm
  rw [h2, Finsupp.sum]
  exact tsum_eq_sum fun q hq => by
    rw [Finsupp.notMem_support_iff.1 hq, Nat.cast_zero, zero_mul]

end Lump

/-- At an outlet and at a call vertex the charge of a visit is the charge of the one production. -/
theorem chargePerNode_vertexLaw_of_not_ordinary (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0)
    {v : V} (hv : 𝔠.kind v ≠ .ordinary) (p : 𝔠.vertexSkeleton.Production v) :
    𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows v = γ v p := by
  have hp : ∀ q : 𝔠.vertexSkeleton.Production v, q = p := by
    rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := p
    rcases hw with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hv
    rcases hu with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd h' hv
    exact Subtype.ext (h.trans h'.symm)
  rw [chargePerNode_apply, tsum_eq_single p fun q hq => absurd (hp q) hq,
    vertexLaw_rows_of_not_ordinary hv, one_mul]

/-- At a charge at most `c` a step costs at most `c`. -/
theorem chargePerNode_vertexLaw_le {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}
    {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0} {v : V} {c : ℝ≥0} (h : ∀ p, γ v p ≤ c) :
    𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows v ≤ c := by
  rw [chargePerNode_apply]
  calc ∑' p, 𝔠.vertexLaw.rows v p * (γ v p : ℝ≥0∞)
      ≤ ∑' p, 𝔠.vertexLaw.rows v p * (c : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul_right (ENNReal.coe_le_coe.2 (h p)) _
    _ = c := by
      rw [ENNReal.tsum_mul_right, show ∑' p, 𝔠.vertexLaw.rows v p = 1 from 𝔠.vertexLaw.tsum_rows v,
        one_mul]

namespace IsReturnTable

variable {t : V → V → ℝ≥0∞}

omit [Countable V] in
/-- For a return table `t`, the sum over the outlets at `w` of a function of the pair itself is
`Σ_x t(w, x)·fe(w, x)` over all `x`. -/
private theorem outletSum_val_eq_tsum (ht : 𝔠.IsReturnTable t) (fe : V × V → ℝ≥0∞) (w : V) :
    outletSum t (fun q : 𝔠.ReturnPair => fe q.1) w = ∑' x, t w x * fe (w, x) :=
  outletSum_eq_tsum (fun _ hx => ht.canReturnBy _ _ (mul_ne_zero_iff.1 hx).1) fun _ _ => rfl

/-- For a finite return table, the entry `t(r)` times a series against the row at `r` of the law of
the table is the series of the return weights, each times the product of the entries of `t` at the
pairs it calls. -/
private theorem mul_tsum_tableLaw_rows_mul (ht : 𝔠.IsReturnTable t)
    (hfin : ∀ v x, t v x ≠ ⊤) (r : 𝔠.ReturnPair)
    (F : 𝔠.returnPairSkeleton.Production r → ℝ≥0∞) :
    t r.1.1 r.1.2 * ∑' p, (ht.tableLaw hfin).rows r p * F p =
      ∑' p, 𝔠.returnWeightTable r p *
        ((𝔠.returnMult r.1.1 r.1.2 p.1).prod fun S k => t S.1 S.2 ^ k) * F p := by
  classical
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [IsReturnTable.tableLaw_rows, fixedPointDualRows_apply,
    prod_returnPairSkeleton_mult (fun q => t q.1 q.2), ← mul_assoc,
    ENNReal.mul_div_cancel (ht.ne_zero_iff.2 r.2) (hfin _ _)]

end IsReturnTable

namespace IsUnitReturnTable

variable {t : V → V → ℝ≥0∞}

/-- The identity of `outletSum_affine` at an outlet `v`. -/
private theorem outletSum_affine_outlet (ht : 𝔠.IsUnitReturnTable t)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (fe : V × V → ℝ≥0∞) {v : V}
    (hk : 𝔠.kind v = .outlet) :
    outletSum t (𝔠.returnPairSkeleton.chargePerNode (𝔠.pairCharge γ)
        (ht.tableLaw ht.ne_top).rows +
      𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw ht.ne_top).rows • fun q => fe q.1) v =
      𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows v +
        (𝔠.visitKernel t • outletSum t fun q : 𝔠.ReturnPair => fe q.1) v := by
  classical
  have hv : 𝔠.IsVertexStep v v := Or.inr ⟨by rw [hk]; exact nofun, rfl⟩
  rw [visitKernel_smul_outlet hk, add_zero]
  rw [outletSum_eq_tsum (g := fun x => if x = v then (γ v ⟨v, hv⟩ : ℝ≥0∞) else 0), tsum_ite_eq]
  · exact (chargePerNode_vertexLaw_of_not_ordinary γ (by rw [hk]; exact nofun) _).symm
  · intro x hx
    by_contra h
    exact hx (if_neg fun h' => h ((canReturnBy_outlet_iff hk).2 h'))
  · intro x hx
    obtain rfl := (canReturnBy_outlet_iff hk).1 hx
    rw [if_pos rfl, Pi.add_apply]
    rw [affine_apply, ht.toIsReturnTable.mul_tsum_tableLaw_rows_mul ht.ne_top ⟨(x, x), hx⟩]
    let F : Option V → ℝ≥0∞ := fun s => s.elim (γ x ⟨x, hv⟩ : ℝ≥0∞) fun _ => 0
    refine (tsum_congr (g := fun p => F p.1) ?_).trans
      ((tsum_returnPairSkeleton_production ⟨(x, x), hx⟩ F ?_).trans ?_)
    · rintro ⟨s, hs⟩
      cases s with
      | none =>
        have h1 : 𝔠.pairCharge γ ⟨(x, x), hx⟩ ⟨none, hs⟩ = γ x ⟨x, hv⟩ := by
          unfold pairCharge
          rw [dif_neg (by change 𝔠.kind x ≠ _; rw [hk]; exact nofun)]
        rw [h1]
        simp [F, returnWeightTable, returnWeight, returnMult]
      | some w => simp [IsReturnStep, hk] at hs
    · intro s hs
      cases s with
      | none => exact hk
      | some w => exact absurd rfl hs
    · simp [F]

/-- The identity of `outletSum_affine` at an ordinary vertex `v`. -/
private theorem outletSum_affine_ordinary (ht : 𝔠.IsUnitReturnTable t)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (fe : V × V → ℝ≥0∞) {v : V}
    (hk : 𝔠.kind v = .ordinary) :
    outletSum t (𝔠.returnPairSkeleton.chargePerNode (𝔠.pairCharge γ)
        (ht.tableLaw ht.ne_top).rows +
      𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw ht.ne_top).rows • fun q => fe q.1) v =
      𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows v +
        (𝔠.visitKernel t • outletSum t fun q : 𝔠.ReturnPair => fe q.1) v := by
  classical
  let γe : V → ℝ≥0∞ := fun w => if h : 𝔠.IsVertexStep v w then (γ v ⟨w, h⟩ : ℝ≥0∞) else 0
  rw [visitKernel_smul_ordinary hk]
  rw [outletSum_eq_tsum (g := fun x => ∑' w, 𝔠.transition v w * t w x * (γe w + fe (w, x)))]
  · have h1 : 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows v =
        ∑' w, 𝔠.transition v w * γe w := by
      rw [chargePerNode_apply]
      refine (tsum_congr (g := fun p : 𝔠.vertexSkeleton.Production v =>
        (fun w => 𝔠.transition v w * γe w) p.1) fun p => ?_).trans
        (tsum_subtype_eq_of_support_subset (s := {w | 𝔠.IsVertexStep v w})
          (f := fun w => 𝔠.transition v w * γe w) fun w hw =>
            Or.inl ⟨hk, (mul_ne_zero_iff.1 hw).1⟩)
      rw [vertexLaw_rows_ordinary hk]
      congr 1
      simp only [γe]
      rw [dif_pos p.2]
      rfl
    rw [h1, ENNReal.tsum_comm, ← ENNReal.tsum_add]
    refine tsum_congr fun w => ?_
    rw [ht.toIsReturnTable.outletSum_val_eq_tsum fe]
    simp only [mul_add, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right, ht.tsum_eq, one_mul]
  · intro x hx
    by_contra h
    refine hx (ENNReal.tsum_eq_zero.2 fun w => ?_)
    by_contra h0
    have h1 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h0).1
    exact h (.ordinary hk h1.1 (ht.canReturnBy _ _ h1.2))
  · intro x hx
    rw [Pi.add_apply]
    rw [affine_apply, ht.toIsReturnTable.mul_tsum_tableLaw_rows_mul ht.ne_top ⟨(v, x), hx⟩]
    let F : Option V → ℝ≥0∞ := fun s =>
      s.elim 0 fun w => 𝔠.transition v w * t w x * (γe w + fe (w, x))
    refine (tsum_congr (g := fun p => F p.1) ?_).trans
      ((tsum_returnPairSkeleton_production ⟨(v, x), hx⟩ F ?_).trans ?_)
    · rintro ⟨s, hs⟩
      cases s with
      | none => simp [IsReturnStep, hk] at hs
      | some w =>
        have h1 : (𝔠.pairCharge γ ⟨(v, x), hx⟩ ⟨some w, hs⟩ : ℝ≥0∞) = γe w := by
          have hs' : 𝔠.IsReturnStep v x (some w) := hs
          unfold pairCharge
          rw [dif_pos (show 𝔠.kind v = .ordinary from hk)]
          simp only [γe]
          rw [dif_pos (hs'.isVertexStep hk)]
        rw [h1, sum_mult_ordinary hk]
        simp [F, returnWeightTable, returnWeight, returnMult_ordinary hk, hk]
    · intro s hs
      cases s with
      | none => exact absurd rfl hs
      | some w =>
        have h1 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hs).1
        exact Or.inl ⟨hk, h1.1, ht.canReturnBy _ _ h1.2⟩
    · simp [F]

/-- The identity of `outletSum_affine` at a call vertex `v`. -/
private theorem outletSum_affine_call (ht : 𝔠.IsUnitReturnTable t)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (fe : V × V → ℝ≥0∞) {v : V}
    (hk : 𝔠.kind v = .call) :
    outletSum t (𝔠.returnPairSkeleton.chargePerNode (𝔠.pairCharge γ)
        (ht.tableLaw ht.ne_top).rows +
      𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw ht.ne_top).rows • fun q => fe q.1) v =
      𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows v +
        (𝔠.visitKernel t • outletSum t fun q : 𝔠.ReturnPair => fe q.1) v := by
  classical
  have hv : 𝔠.IsVertexStep v v := Or.inr ⟨by rw [hk]; exact nofun, rfl⟩
  rw [visitKernel_smul_call hk]
  rw [outletSum_eq_tsum (g := fun x => ∑' y, t (𝔠.inlet v) y * t (𝔠.returnVertex v y) x *
    (γ v ⟨v, hv⟩ + (fe (𝔠.inlet v, y) + fe (𝔠.returnVertex v y, x))))]
  · have h1 : 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows v = γ v ⟨v, hv⟩ :=
      chargePerNode_vertexLaw_of_not_ordinary γ (by rw [hk]; exact nofun) _
    have h2 : ∀ y, ∑' x, t (𝔠.inlet v) y * t (𝔠.returnVertex v y) x *
        (γ v ⟨v, hv⟩ + (fe (𝔠.inlet v, y) + fe (𝔠.returnVertex v y, x))) =
        t (𝔠.inlet v) y * γ v ⟨v, hv⟩ + (t (𝔠.inlet v) y * fe (𝔠.inlet v, y) +
          t (𝔠.inlet v) y * outletSum t (fun q : 𝔠.ReturnPair => fe q.1) (𝔠.returnVertex v y)) := by
      intro y
      rw [ht.toIsReturnTable.outletSum_val_eq_tsum fe]
      simp only [mul_add, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_right, ht.tsum_eq, one_mul]
    rw [h1, ENNReal.tsum_comm, tsum_congr h2, ENNReal.tsum_add, ENNReal.tsum_add,
      ENNReal.tsum_mul_right, ht.tsum_eq, one_mul, ht.toIsReturnTable.outletSum_val_eq_tsum fe]
  · intro x hx
    by_contra h
    refine hx (ENNReal.tsum_eq_zero.2 fun y => ?_)
    by_contra h0
    have h1 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h0).1
    have h2 := ht.canReturnBy _ _ h1.1
    exact h (.call hk (mem_outlets_of_canReturnBy h2) h2 (ht.canReturnBy _ _ h1.2))
  · intro x hx
    rw [Pi.add_apply]
    rw [affine_apply, ht.toIsReturnTable.mul_tsum_tableLaw_rows_mul ht.ne_top ⟨(v, x), hx⟩]
    let F : Option V → ℝ≥0∞ := fun s =>
      s.elim 0 fun y => t (𝔠.inlet v) y * t (𝔠.returnVertex v y) x *
        (γ v ⟨v, hv⟩ + (fe (𝔠.inlet v, y) + fe (𝔠.returnVertex v y, x)))
    refine (tsum_congr (g := fun p => F p.1) ?_).trans
      ((tsum_returnPairSkeleton_production ⟨(v, x), hx⟩ F ?_).trans ?_)
    · rintro ⟨s, hs⟩
      cases s with
      | none => simp [IsReturnStep, hk] at hs
      | some y =>
        have h1 : 𝔠.pairCharge γ ⟨(v, x), hx⟩ ⟨some y, hs⟩ = γ v ⟨v, hv⟩ := by
          unfold pairCharge
          rw [dif_neg (by change 𝔠.kind v ≠ _; rw [hk]; exact nofun)]
        have h2 := prod_single_add_single (𝔠.inlet v, y) (𝔠.returnVertex v y, x)
          (fun q : V × V => t q.1 q.2)
        rw [h1, sum_mult_call hk]
        simp only [returnMult_call hk]
        rw [h2]
        simp [F, returnWeightTable, returnWeight, hk]
    · intro s hs
      cases s with
      | none => exact absurd rfl hs
      | some y =>
        have h1 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hs).1
        have h2 := ht.canReturnBy _ _ h1.1
        exact Or.inr ⟨hk, mem_outlets_of_canReturnBy h2, h2, ht.canReturnBy _ _ h1.2⟩
    · simp [F]

/-- **One step of the visits**: for a unit return table `t`, one step of the law of the table on the
returnable pairs, summed over the outlets, is one step of the matrix of the visits; the charge of
the chain read on its returnable pairs becomes the charge of a visit. -/
theorem outletSum_affine (ht : 𝔠.IsUnitReturnTable t)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (f : 𝔠.ReturnPair → ℝ≥0∞) :
    outletSum t (𝔠.returnPairSkeleton.chargePerNode (𝔠.pairCharge γ)
        (ht.tableLaw ht.ne_top).rows +
      𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw ht.ne_top).rows • f) =
      𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows + 𝔠.visitKernel t • outletSum t f := by
  obtain ⟨fe, rfl⟩ : ∃ fe : V × V → ℝ≥0∞, f = fun q => fe q.1 := by
    classical
    exact ⟨fun q => if h : 𝔠.CanReturnBy q.1 q.2 then f ⟨q, h⟩ else 0,
      funext fun q => by dsimp only; rw [dif_pos q.2]⟩
  funext v
  rw [Pi.add_apply]
  rcases hk : 𝔠.kind v with _ | _ | _
  · exact ht.outletSum_affine_outlet γ fe hk
  · exact ht.outletSum_affine_ordinary γ fe hk
  · exact ht.outletSum_affine_call γ fe hk

/-- For a unit return table `t`, the mean matrix of the law of `t`, applied to a function and summed
over the outlets with the weights `t`, is the matrix of the visits applied to the sums of the
function over the outlets with the same weights. -/
theorem outletSum_meanMatrix (ht : 𝔠.IsUnitReturnTable t) (f : 𝔠.ReturnPair → ℝ≥0∞) :
    outletSum t (𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw ht.ne_top).rows • f) =
      𝔠.visitKernel t • outletSum t f := by
  have h := ht.outletSum_affine (fun _ _ => 0) f
  have h1 : 𝔠.pairCharge (fun _ _ => 0) = fun _ _ => 0 := by
    funext r p
    obtain ⟨q, hq⟩ := exists_pairCharge_eq (𝔠 := 𝔠) (fun _ _ => 0) r p
    exact hq
  have h2 : 𝔠.returnPairSkeleton.chargePerNode (fun _ _ => 0) (ht.tableLaw ht.ne_top).rows = 0 := by
    funext r; simp [chargePerNode_apply]
  have h3 : 𝔠.vertexSkeleton.chargePerNode (fun _ _ => 0) 𝔠.vertexLaw.rows = 0 := by
    funext v; simp [chargePerNode_apply]
  rwa [h1, h2, h3, zero_add, zero_add] at h

/-- For a unit return table `t`, the charge of a visit to a returnable pair under the law of `t`, at
the chain's charge read on the pairs, summed over the outlets with the weights `t`, is the charge of
a visit to the vertex. -/
theorem outletSum_chargePerNode (ht : 𝔠.IsUnitReturnTable t)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) :
    outletSum t (𝔠.returnPairSkeleton.chargePerNode (𝔠.pairCharge γ)
      (ht.tableLaw ht.ne_top).rows) = 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows := by
  have h := ht.outletSum_affine γ 0
  have h0 : outletSum t (0 : 𝔠.ReturnPair → ℝ≥0∞) = 0 := by
    funext v; simp [outletSum]
  rwa [smul_zero, add_zero, h0, smul_zero, add_zero] at h

/-- **The expected charge under the law of a unit return table, summed over the outlets**, is the
potential of the charge of a visit under the matrix of the visits. -/
theorem outletSum_expectedCharge (ht : 𝔠.IsUnitReturnTable t)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) :
    outletSum t (𝔠.returnPairSkeleton.expectedCharge (𝔠.pairCharge γ)
      (ht.tableLaw ht.ne_top).rows) =
      (𝔠.visitKernel t).potential (𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows) := by
  have hpow : ∀ (n : ℕ) (f : 𝔠.ReturnPair → ℝ≥0∞),
      outletSum t (𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw ht.ne_top).rows ^ n • f) =
        𝔠.visitKernel t ^ n • outletSum t f := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [(NonnegKernel.pow_succ_smul _ n f).1, ih, ht.outletSum_meanMatrix,
        (NonnegKernel.pow_succ_smul _ n _).1]
  funext v
  rw [NonnegKernel.potential_apply, ← ht.outletSum_chargePerNode γ]
  unfold outletSum expectedCharge
  simp only [NonnegKernel.potential_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n => congrFun (hpow n _) v

end IsUnitReturnTable

/-! ### The expected charge of a chain that returns with probability one -/

theorem tableLaw_returnProb_rows
    (h : ∀ v x, 𝔠.returnProb v x ≠ ⊤) :
    (𝔠.isReturnTable_returnProb.tableLaw h).rows = 𝔠.pairLaw.rows := by
  funext r p
  rw [IsReturnTable.tableLaw_rows, fixedPointDualRows_apply, pairLaw_rows,
    prod_returnPairSkeleton_mult (fun q => 𝔠.returnProb q.1 q.2)]
  rfl

theorem returningCharge_eq_outletSum (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0) :
    𝔠.returningCharge γ =
      outletSum 𝔠.returnProb (𝔠.returnPairSkeleton.expectedCharge γ 𝔠.pairLaw.rows) :=
  funext fun _ => (outletSum_eq _ _).symm

/-- **The expected charge of a chain that returns with probability one**: at every chain, with any
number of outlets, that returns with probability one from every vertex, and at every charge, the
expected charge of the run is the potential of the charge of a visit under the matrix of the visits
read at the return probabilities. The returning charge is read on the run by
`RecursiveMarkovChain.setLIntegral_returnPaths_stackRunCharge`, and the potential by
`RecursiveMarkovChain.lintegral_stackRunCharge`. -/
theorem returningCharge_eq_potential (h : ∀ v, ∑' x, 𝔠.returnProb v x = 1)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) :
    𝔠.returningCharge (𝔠.pairCharge γ) = (𝔠.visitKernel 𝔠.returnProb).potential
      (𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows) := by
  have ht := isUnitReturnTable_returnProb h
  rw [returningCharge_eq_outletSum, ← ht.outletSum_expectedCharge γ, tableLaw_returnProb_rows]

/-! ### The certificate -/

variable (𝔠) in
/-- A **super-solution of the chain's system of equations**: every equation of the system holds as
an inequality, its right side at most its left. It is asked at the outlets of the routine of each
vertex. -/
structure IsReturnSupersolution (u : V → V → ℝ≥0∞) : Prop where
  /-- The inequality at an ordinary vertex. -/
  ordinary : ∀ v, 𝔠.kind v = .ordinary → ∀ x ∈ 𝔠.outlets (𝔠.routine v),
    ∑' w, 𝔠.transition v w * u w x ≤ u v x
  /-- The inequality at an outlet. -/
  outlet : ∀ x, 𝔠.kind x = .outlet → 1 ≤ u x x
  /-- The inequality at a call vertex. -/
  call : ∀ c, 𝔠.kind c = .call → ∀ x ∈ 𝔠.outlets (𝔠.routine c),
    ∑' y : 𝔠.outlets (𝔠.routine (𝔠.inlet c)), u (𝔠.inlet c) y.1 * u (𝔠.returnVertex c y.1) x ≤
      u c x

/-- The return probabilities are at most every super-solution of the chain's system, at every
returnable pair. -/
theorem IsReturnSupersolution.returnProb_le_of_canReturnBy {u : V → V → ℝ≥0∞}
    (hu : 𝔠.IsReturnSupersolution u)
    {v x : V} (hx : 𝔠.CanReturnBy v x) : 𝔠.returnProb v x ≤ u v x := by
  classical
  let t : V → V → ℝ≥0∞ := fun v x => if 𝔠.CanReturnBy v x then u v x else 0
  have ht0 : ∀ v x, ¬𝔠.CanReturnBy v x → t v x = 0 := fun v x h => if_neg h
  have htu : ∀ v x, t v x ≤ u v x := fun v x => by
    simp only [t]; split_ifs
    · exact le_rfl
    · exact zero_le
  have hle : 𝔠.returnPairSkeleton.generatingMap 𝔠.returnWeightTable (fun q => t q.1.1 q.1.2) ≤
      fun q => t q.1.1 q.1.2 := by
    intro q
    have hm := mem_outlets_of_canReturnBy q.2
    refine le_trans ?_ (le_of_eq (if_pos q.2 : t q.1.1 q.1.2 = u q.1.1 q.1.2).symm)
    rcases hk : 𝔠.kind q.1.1 with _ | _ | _
    · rw [generatingMap_returnWeightTable_outlet hk, (canReturnBy_outlet_iff hk).1 q.2]
      exact hu.outlet _ hk
    · rw [generatingMap_returnWeightTable_ordinary ht0 hk]
      exact (ENNReal.tsum_le_tsum fun w => mul_le_mul_right (htu _ _) _).trans
        (hu.ordinary _ hk _ hm)
    · rw [generatingMap_returnWeightTable_call ht0 hk]
      have h1 := tsum_subtype_eq_of_support_subset (s := 𝔠.outlets (𝔠.routine (𝔠.inlet q.1.1)))
        (f := fun y => t (𝔠.inlet q.1.1) y * t (𝔠.returnVertex q.1.1 y) q.1.2) fun y hy =>
        mem_outlets_of_canReturnBy (𝔠 := 𝔠) (by
          by_contra h'; exact (mul_ne_zero_iff.1 hy).1 (ht0 _ _ h'))
      rw [← h1]
      exact (ENNReal.tsum_le_tsum fun y => mul_le_mul' (htu _ _) (htu _ _)).trans
        (hu.call _ hk _ hm)
  have h1 := extinctionVector_le_of_generatingMap_le hle ⟨(v, x), hx⟩
  rw [extinctionVector_returnWeightTable] at h1
  exact h1.trans (htu v x)

theorem IsReturnSupersolution.returnProb_le {u : V → V → ℝ≥0∞} (hu : 𝔠.IsReturnSupersolution u)
    (v x : V) : 𝔠.returnProb v x ≤ u v x := by
  by_cases hx : 𝔠.CanReturnBy v x
  · exact hu.returnProb_le_of_canReturnBy hx
  · rw [returnProb_eq_zero hx]; exact zero_le

variable (𝔠) in
/-- The return probabilities are a super-solution. -/
theorem isReturnSupersolution_returnProb : 𝔠.IsReturnSupersolution 𝔠.returnProb :=
  have h := 𝔠.isReturnTable_returnProb.isReturnSolution
  ⟨fun v hv x hx => (h.ordinary v hv x hx).ge, fun x hx => (h.outlet_self x hx).ge,
    fun c hc x hx => (h.call c hc x hx).ge⟩

/-- The probability of not returning is a fixed point of the matrix of the visits read at the return
probabilities. -/
theorem outcomeProb_noReturn_eq_visitKernel :
    (fun v => 𝔠.outcomeProb (𝔠.pair v none)) =
      𝔠.visitKernel 𝔠.returnProb • fun v => 𝔠.outcomeProb (𝔠.pair v none) := by
  classical
  obtain ⟨-, -, h1, h2, h3, -⟩ := outcomeProb_fixedPoint_not_least (𝔠 := 𝔠)
  funext v
  rcases hk : 𝔠.kind v with _ | _ | _
  · rw [visitKernel_smul_outlet hk]; exact h3 v hk
  · rw [visitKernel_smul_ordinary hk]; exact h1 v hk
  · rw [visitKernel_smul_call hk]
    refine (h2 v hk).trans ?_
    congr 1
    refine (tsum_congr fun y => ?_).trans (tsum_subtype_eq_of_support_subset
      (s := 𝔠.outlets (𝔠.routine (𝔠.inlet v)))
      (f := fun y => 𝔠.returnProb (𝔠.inlet v) y *
        𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex v y) none)) fun y hy =>
      mem_outlets_of_canReturnBy (returnProb_ne_zero_iff.1 (mul_ne_zero_iff.1 hy).1))
    rw [outcomeProb_pair_some y.2, returnProb_of_mem y.2]

theorem tsum_returnProb_eq_one_iff (v : V) :
    ∑' x, 𝔠.returnProb v x = 1 ↔ 𝔠.outcomeProb (𝔠.pair v none) = 0 := by
  have h := outcomeProb_pair_none_add_tsum_eq_one (𝔠 := 𝔠) v
  rw [← tsum_returnProb_eq] at h
  constructor
  · intro h1
    rw [h1] at h
    have h2 : 𝔠.outcomeProb (𝔠.pair v none) + 1 = 0 + 1 := by rw [h, zero_add]
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 h2
  · intro h1
    rwa [h1, zero_add] at h

/-- **The certificate of return, sound**: let `u` be a super-solution of the chain's system of
equations and `y` a finite function on the vertices with `d + M_u y ≤ y`, where `d` is the charge of
a visit and the charge has a floor. Then the chain, with countably many vertices and any number of
outlets, returns with probability one from every vertex, `u` bounds the return probabilities and `y`
the expected charge of the run. -/
theorem returns_of_certificate {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0}
    (hγ : 𝔠.vertexSkeleton.HasChargeFloor γ) {u : V → V → ℝ≥0∞} (hu : 𝔠.IsReturnSupersolution u)
    {y : V → ℝ≥0∞} (hy : ∀ v, y v ≠ ⊤)
    (h : 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows + 𝔠.visitKernel u • y ≤ y) :
    (∀ v, ∑' x, 𝔠.returnProb v x = 1) ∧ (∀ v x, 𝔠.returnProb v x ≤ u v x) ∧
      ∀ v, 𝔠.returningCharge (𝔠.pairCharge γ) v ≤ y v := by
  set d := 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows with hd
  have hM : d + 𝔠.visitKernel 𝔠.returnProb • y ≤ y :=
    (add_le_add le_rfl (NonnegKernel.smul_mono_left (visitKernel_mono hu.returnProb_le) y)).trans h
  have hpot : (𝔠.visitKernel 𝔠.returnProb).potential d ≤ y := NonnegKernel.potential_le_of_le _ hM
  obtain ⟨c, hc, hfl⟩ := hγ
  have hcd : ∀ v, (c : ℝ≥0∞) ≤ d v := by
    intro v
    rw [hd, chargePerNode_apply]
    calc (c : ℝ≥0∞) = ∑' p, 𝔠.vertexLaw.rows v p * c := by
          rw [ENNReal.tsum_mul_right, 𝔠.vertexLaw.tsum_rows, one_mul]
      _ ≤ _ := ENNReal.tsum_le_tsum fun p =>
          mul_le_mul_right (ENNReal.coe_le_coe.2 (hfl v p)) _
  have hz : ∀ v, 𝔠.outcomeProb (𝔠.pair v none) = 0 := by
    intro v
    set z : V → ℝ≥0∞ := fun v => 𝔠.outcomeProb (𝔠.pair v none) with hzdef
    have hzn : ∀ n : ℕ, z = 𝔠.visitKernel 𝔠.returnProb ^ n • z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [(NonnegKernel.pow_succ_smul _ n z).1, ← outcomeProb_noReturn_eq_visitKernel, ← ih]
    have hzd : ∀ v, c * z v ≤ d v := fun v =>
      (mul_le_mul_right (outcomeProb_le_one _) _).trans ((mul_one _).trans_le (hcd v))
    have hpz : ∀ n : ℕ, c * z v ≤ (𝔠.visitKernel 𝔠.returnProb ^ n • d) v := by
      intro n
      have h1 := NonnegKernel.smul_mono_right (𝔠.visitKernel 𝔠.returnProb ^ n)
        (y := (c : ℝ≥0∞) • z) (z := d) hzd v
      rw [smul_comm, ← hzn n] at h1
      exact h1
    have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      (ne_top_of_le_ne_top (hy v) (hpot v))
    have h2 : c * z v ≤ 0 := ge_of_tendsto' hlim hpz
    exact (mul_eq_zero.1 (le_antisymm h2 zero_le)).resolve_left (by exact_mod_cast hc.ne')
  have hone : ∀ v, ∑' x, 𝔠.returnProb v x = 1 := fun v => (tsum_returnProb_eq_one_iff v).2 (hz v)
  refine ⟨hone, hu.returnProb_le, fun v => ?_⟩
  rw [returningCharge_eq_potential hone]
  exact hpot v

/-- **The certificate of return**: at a charge with a charge floor, a chain with countably many
vertices and any number of outlets returns with probability one from every vertex at finite expected
charge exactly when a finite super-solution `u` of its system of equations and a finite function `y`
with `d + M_u y ≤ y` exist, `d` the charge of a visit. -/
theorem returns_finite_iff_exists_certificate {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0}
    (hγ : 𝔠.vertexSkeleton.HasChargeFloor γ) :
    ((∀ v, ∑' x, 𝔠.returnProb v x = 1) ∧ ∀ v, 𝔠.returningCharge (𝔠.pairCharge γ) v ≠ ⊤) ↔
      ∃ u : V → V → ℝ≥0∞, 𝔠.IsReturnSupersolution u ∧ (∀ v x, u v x ≠ ⊤) ∧
        ∃ y : V → ℝ≥0∞, (∀ v, y v ≠ ⊤) ∧
          𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows + 𝔠.visitKernel u • y ≤ y := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨𝔠.returnProb, 𝔠.isReturnSupersolution_returnProb, returnProb_ne_top, _, h2, ?_⟩
    rw [returningCharge_eq_potential h1]
    exact (NonnegKernel.potential_eq _ _).ge
  · rintro ⟨u, hu, -, y, hy, h⟩
    obtain ⟨h1, -, h2⟩ := returns_of_certificate hγ hu hy h
    exact ⟨h1, fun v => ne_top_of_le_ne_top (hy v) (h2 v)⟩

end RecursiveMarkovChain

end PricedGrammars
