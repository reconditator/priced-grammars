/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinKernel
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegKernel.MartinCompactification
import PricedGrammars.Classical.NonnegKernel.MartinReferenceUncountableWitness

/-!
# A Martin reference exists exactly when the Green kernel is finite

On a countable index, a nonnegative kernel whose Green kernel is finite at every pair of states
has a Martin reference, positive at every state and of finite total mass; and given any function
`h` finite at every state, the reference can be chosen with `∑' i, π i * h i` finite as well. The
reference is built from an enumeration `e` of the index: `π i = 2^{−e(i)}/c(i)` with
`c(i) = 1 + h(i) + Σ_{e(j) ≤ e(i)} G(i, j)`, so that `π i·G(i, j) ≤ 2^{−e(i)}` once `e(i) ≥ e(j)`,
and the Green measure at `j` is a finite sum plus a geometric tail. Conversely, on every index a
Martin reference makes every entry of the Green kernel finite
(`NonnegKernel.IsMartinReference.green_apply_ne_top`), so on a countable index the two are
equivalent. On an uncountable index the zero kernel has a finite Green kernel and no Martin
reference of finite total mass.

## Main results

* `NonnegKernel.exists_isMartinReference_tsum_mul_ne_top_of_green_ne_top` — countable index,
  `G(i, j) < ∞` for all `i, j`, `h` finite: a Martin reference positive at every state, of finite
  total mass, with `∑' i, π i * h i < ∞`.
* `NonnegKernel.exists_isMartinReference_of_green_ne_top` — the same without `h`: a Martin
  reference positive at every state and of finite total mass.
* `NonnegKernel.green_ne_top_tfae` — countable index: every entry of the Green kernel is finite;
  there is a Martin reference; there is one positive at every state; there is one positive at
  every state and of finite total mass — the four are equivalent.
* `NonnegKernel.MartinReferenceWitness.zero_green_ne_top_and_not_exists_tsum_ne_top` — on an
  uncountable index, every entry of the Green kernel of the zero kernel is finite, and the zero
  kernel has no Martin reference of finite total mass.

## Modeling decisions

* The reference measure is a function `ι → [0, ∞]`; "finite total mass" is `∑' i, π i ≠ ⊤`. The
  enumeration is the injection into `ℕ` that a countable type carries.

## Scope

* The existence theorems and the equivalence take a countable index (the direction from a Martin
  reference to a finite Green kernel holds on every index); on an uncountable index the zero
  kernel has every entry of its Green kernel finite and no Martin reference of finite total mass
  (`NonnegKernel.MartinReferenceWitness.zero_green_ne_top_and_not_exists_tsum_ne_top`). Whether
  on an uncountable index a finite Green kernel gives a Martin reference at all is not addressed.
* A Martin reference asks that the columns `Σ_i π i G(i, j)` be positive and finite; by the
  equivalence, a kernel with some infinite entry of its Green kernel has none, so the finiteness
  hypothesis of the existence theorems excludes no kernel that has a Martin reference.

## Tags

Martin reference, reference measure, Green kernel, transient kernel, countable index
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **A Martin reference exists when the Green kernel is finite, with a given function of finite
reference mass**: on a countable index, if every entry of the Green kernel of `K` is finite, then
for every `h` finite at every state there is a Martin reference `π` of `K`, positive at every
state, with `∑' i, π i` and `∑' i, π i * h i` finite. -/
theorem exists_isMartinReference_tsum_mul_ne_top_of_green_ne_top [Countable ι]
    {K : NonnegKernel ι} (hG : ∀ i j, green K i j ≠ ⊤) (h : ι → ℝ≥0∞) (hh : ∀ i, h i ≠ ⊤) :
    ∃ π : ι → ℝ≥0∞, (∀ i, π i ≠ 0) ∧ IsMartinReference K π ∧ ∑' i, π i ≠ ⊤ ∧
      ∑' i, π i * h i ≠ ⊤ := by
  classical
  let _ := Encodable.ofCountable ι
  have hinj : Function.Injective (Encodable.encode : ι → ℕ) := Encodable.encode_injective
  have hfin : ∀ i : ι, {j : ι | Encodable.encode j ≤ Encodable.encode i}.Finite := fun i =>
    (Set.finite_le_nat (Encodable.encode i)).preimage hinj.injOn
  set c : ι → ℝ≥0∞ := fun i => 1 + h i + ∑ j ∈ (hfin i).toFinset, green K i j with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => ne_of_gt (lt_of_lt_of_le one_pos (by
    simp only [hc, add_assoc]; exact le_self_add))
  have hctop : ∀ i, c i ≠ ⊤ := fun i => by
    simp only [hc]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hh i⟩,
      ENNReal.sum_ne_top.2 fun j _ => hG i j⟩
  set π : ι → ℝ≥0∞ := fun i => 2⁻¹ ^ Encodable.encode i / c i with hπ
  have hkey : ∀ i x, x ≤ c i → π i * x ≤ 2⁻¹ ^ Encodable.encode i := fun i x hx => by
    simp only [hπ, div_eq_mul_inv, mul_assoc]
    refine mul_le_of_le_one_right' ?_
    rw [mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hx)
  have hgeo : ∑' i, (2⁻¹ : ℝ≥0∞) ^ Encodable.encode i ≠ ⊤ :=
    have h2 : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := by
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    ne_top_of_le_ne_top h2 (ENNReal.tsum_comp_le_tsum_of_injective hinj fun n => (2⁻¹ : ℝ≥0∞) ^ n)
  have h1c : ∀ i, 1 ≤ c i := fun i => by simp only [hc, add_assoc]; exact le_self_add
  have hπle : ∀ i, π i ≤ 2⁻¹ ^ Encodable.encode i := fun i => by
    simpa using hkey i 1 (h1c i)
  have hπ1 : ∀ i, π i ≤ 1 := fun i =>
    (hπle i).trans (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 (by norm_num)))
  have hπ0 : ∀ i, π i ≠ 0 := fun i =>
    (ENNReal.div_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)) (hctop i)).ne'
  refine ⟨π, hπ0, fun j => ⟨?_, ?_⟩, ne_top_of_le_ne_top hgeo (ENNReal.tsum_le_tsum hπle),
    ne_top_of_le_ne_top hgeo (ENNReal.tsum_le_tsum fun i => hkey i (h i) ?_)⟩
  · rw [refGreen_apply]
    refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum j))
    exact ENNReal.mul_pos (hπ0 j) ((green_apply_ne_zero_iff K j j).2 Relation.ReflTransGen.refl)
  · have hT : {i : ι | Encodable.encode i < Encodable.encode j}.Finite :=
      (Set.finite_lt_nat (Encodable.encode j)).preimage hinj.injOn
    rw [refGreen_apply]
    refine ne_top_of_le_ne_top (b := ∑' i, ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode i +
      if Encodable.encode i < Encodable.encode j then green K i j else 0)) ?_
      (ENNReal.tsum_le_tsum fun i => ?_)
    · rw [ENNReal.tsum_add]
      refine ENNReal.add_ne_top.2 ⟨hgeo, ?_⟩
      rw [tsum_eq_sum (s := hT.toFinset) fun i hi => by
        rw [Set.Finite.mem_toFinset] at hi; exact if_neg hi]
      exact ENNReal.sum_ne_top.2 fun i _ => by split_ifs <;> simp [hG i j]
    · by_cases hij : Encodable.encode i < Encodable.encode j
      · rw [if_pos hij]
        exact le_add_left ((mul_le_of_le_one_left' (hπ1 i)))
      · rw [if_neg hij, add_zero]
        refine hkey i _ ?_
        have hmem : j ∈ (hfin i).toFinset := by
          rw [Set.Finite.mem_toFinset]; exact not_lt.1 hij
        exact (Finset.single_le_sum (f := fun j => green K i j) (fun _ _ => zero_le)
          hmem).trans le_add_self
  · simp only [hc]; exact le_add_right le_add_self

/-- **A Martin reference exists when the Green kernel is finite**: on a countable index, if every
entry of the Green kernel of `K` is finite, `K` has a Martin reference positive at every state
and of finite total mass. -/
theorem exists_isMartinReference_of_green_ne_top [Countable ι] {K : NonnegKernel ι}
    (hG : ∀ i j, green K i j ≠ ⊤) :
    ∃ π : ι → ℝ≥0∞, (∀ i, π i ≠ 0) ∧ IsMartinReference K π ∧ ∑' i, π i ≠ ⊤ := by
  obtain ⟨π, h0, hπ, hsum, -⟩ :=
    exists_isMartinReference_tsum_mul_ne_top_of_green_ne_top hG 0 fun _ => ENNReal.zero_ne_top
  exact ⟨π, h0, hπ, hsum⟩

/-- **A Martin reference exists exactly when the Green kernel is finite**: on a countable index the
following are equivalent for a nonnegative kernel `K`: every entry of the Green kernel of `K` is
finite; `K` has a Martin reference; `K` has a Martin reference positive at every state; `K` has a
Martin reference positive at every state and of finite total mass. -/
theorem green_ne_top_tfae [Countable ι] (K : NonnegKernel ι) :
    [∀ i j, green K i j ≠ ⊤,
      ∃ π : ι → ℝ≥0∞, IsMartinReference K π,
      ∃ π : ι → ℝ≥0∞, (∀ i, π i ≠ 0) ∧ IsMartinReference K π,
      ∃ π : ι → ℝ≥0∞, (∀ i, π i ≠ 0) ∧ IsMartinReference K π ∧ ∑' i, π i ≠ ⊤].TFAE := by
  tfae_have 1 → 4 := exists_isMartinReference_of_green_ne_top
  tfae_have 4 → 3 := fun ⟨π, h0, hπ, _⟩ => ⟨π, h0, hπ⟩
  tfae_have 3 → 2 := fun ⟨π, _, hπ⟩ => ⟨π, hπ⟩
  tfae_have 2 → 1 := fun ⟨_, hπ⟩ => hπ.green_apply_ne_top
  tfae_finish

end NonnegKernel

namespace NonnegKernel.MartinReferenceWitness

/-- **A finite Green kernel without a Martin reference of finite total mass on an uncountable
index**: for the zero kernel on an uncountable index, every entry of the Green kernel is finite,
and no Martin reference has finite total mass; so
`NonnegKernel.exists_isMartinReference_of_green_ne_top` fails without its countable index. -/
theorem zero_green_ne_top_and_not_exists_tsum_ne_top {ι : Type*} [Uncountable ι] :
    (∀ i j, green (0 : NonnegKernel ι) i j ≠ ⊤) ∧
      ¬ ∃ π : ι → ℝ≥0∞, IsMartinReference (0 : NonnegKernel ι) π ∧ ∑' i, π i ≠ ⊤ :=
  ⟨zero_isMartinReference_and_not_exists_tsum_ne_top.1.green_apply_ne_top,
    zero_isMartinReference_and_not_exists_tsum_ne_top.2⟩

end NonnegKernel.MartinReferenceWitness
