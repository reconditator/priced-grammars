/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion

/-!
# The branching process of the system unrolled by depth

The offspring array of a multitype process is matched with that of the system whose types carry the
generation modulo `H`. This module defines that system on `Fin H`, shows that reading its array back
gives the law of the original array, and that its generations are the generations of the original at
the residue of the generation number.

## Main definitions

* `depthUnrolledFin` — the system whose types are a type and a residue modulo `H`.
* `residueFin`, `forgetResidue`, `startAtZero` — the residue of a generation, the array read back,
  and the start at residue zero.

## Main results

* `generationVector_startAtZero` — on an array whose individuals have children at the next residue
  only, generation `n` of the unrolled process started at residue zero is, at the residue of `n`,
  generation `n` of the process read back.
* `map_forgetResidue` — for a probabilistic system, the unrolled offspring array, read back, has the
  law of the offspring array of the system.
* `meanMatrix_depthUnrolledFin_pow_apply` — the powers of the unrolled mean matrix.

## Modeling decisions

* Residues are elements of `Fin H` with `0 < H`; `meanMatrix_depthUnrolledFin_eq` identifies the
  mean matrix with that of `MonotonePolySystem.depthUnrolledMod`.

## Scope

* Finitely many types.

## Tags

multitype branching, depth residue, offspring array
-/

@[expose] public section

open MonotonePolySystem MeasureTheory MultitypeGaltonWatson

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The residue of `n` modulo `H`, as an element of `Fin H`. -/
def residueFin {H : ℕ} (hH : 0 < H) (n : ℕ) : Fin H := ⟨n % H, Nat.mod_lt n hH⟩

/-- The residue after the residue of `n` is the residue of `n + 1`. -/
theorem residueFin_succ {H : ℕ} (hH : 0 < H) (n : ℕ) :
    residueFin hH ((residueFin hH n).val + 1) = residueFin hH (n + 1) :=
  Fin.ext (Nat.mod_add_mod n H 1)

/-- The offspring array of the unrolled system read as one of the system: the entry of the
`i`-th type-`R` individual of generation `n` is read at the residue of `n`, its children at that
of `n + 1`. -/
def forgetResidue {H : ℕ} (hH : 0 < H) (ω' : ℕ → (V × Fin H) × ℕ → (V × Fin H) → ℕ) :
    ℕ → V × ℕ → V → ℕ :=
  fun n j S => ω' n ((j.1, residueFin hH n), j.2) (S, residueFin hH (n + 1))

omit [Fintype V] [DecidableEq V] in
/-- Reading the array back is measurable. -/
theorem measurable_forgetResidue {H : ℕ} (hH : 0 < H) : Measurable (forgetResidue (V := V) hH) := by
  refine measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun S => ?_
  exact (measurable_pi_apply (S, residueFin hH (n + 1))).comp
    ((measurable_pi_apply ((j.1, residueFin hH n), j.2)).comp (measurable_pi_apply n))

/-- The start of the unrolled process: the start `z₀` of the system at residue zero, and nothing
at the other residues. -/
def startAtZero {H : ℕ} (hH : 0 < H) (z₀ : V → ℕ) : V × Fin H → ℕ :=
  fun q => if q.2 = residueFin hH 0 then z₀ q.1 else 0

omit [DecidableEq V] in
/-- On an array of the unrolled system whose individuals have children at the next residue only,
generation `n` started at residue zero is, at the residue of `n`, generation `n` of the system
on the array read back, and zero at the other residues. -/
theorem generationVector_startAtZero {H : ℕ} (hH : 0 < H) (z₀ : V → ℕ)
    {ω' : ℕ → (V × Fin H) × ℕ → (V × Fin H) → ℕ}
    (hsupp : ∀ n (p : V × Fin H) (i : ℕ) (q : V × Fin H),
      q.2 ≠ residueFin hH (p.2.val + 1) → ω' n (p, i) q = 0) :
    ∀ n (q : V × Fin H), generationVector (startAtZero hH z₀) n ω' q =
      if q.2 = residueFin hH n then generationVector z₀ n (forgetResidue hH ω') q.1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro q
    rw [generationVector_zero, generationVector_zero]
    rfl
  | succ n ih =>
    intro q
    rw [generationVector_succ, Fintype.sum_prod_type]
    have hinner : ∀ R : V, ∑ t : Fin H,
        ∑ i ∈ Finset.range (generationVector (startAtZero hH z₀) n ω' (R, t)),
          ω' n ((R, t), i) q =
        ∑ i ∈ Finset.range (generationVector z₀ n (forgetResidue hH ω') R),
          ω' n ((R, residueFin hH n), i) q := by
      intro R
      rw [Finset.sum_eq_single (residueFin hH n)]
      · rw [ih (R, residueFin hH n), if_pos rfl]
      · intro t _ ht
        rw [ih (R, t), if_neg ht, Finset.range_zero, Finset.sum_empty]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun R _ => hinner R]
    split_ifs with hq
    · rw [generationVector_succ]
      refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun i _ => ?_
      change ω' n ((R, residueFin hH n), i) q =
        ω' n ((R, residueFin hH n), i) (q.1, residueFin hH (n + 1))
      rw [← hq]
    · refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun i _ => ?_
      refine hsupp n (R, residueFin hH n) i q ?_
      change q.2 ≠ residueFin hH ((residueFin hH n).val + 1)
      rw [residueFin_succ]
      exact hq

/-! ### Residues in `Fin` -/

/-- In `ZMod (h + 1)`, `s = i + n` says that `s` is the residue in `Fin (h + 1)` of the value of
`i` plus `n`. -/
theorem eq_add_natCast_iff_residueFin {h : ℕ} (i s : ZMod (h + 1)) (n : ℕ) :
    s = i + n ↔ @Eq (Fin (h + 1)) s (residueFin h.succ_pos (ZMod.val i + n)) := by
  rw [← (ZMod.val_injective (h + 1)).eq_iff, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  exact (Fin.ext_iff (a := s) (b := residueFin h.succ_pos (ZMod.val i + n))).symm

end MultitypeGaltonWatson

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **system unrolled by depth** on `Fin H`: its types are the pairs `(R, t)` of a type and
a residue modulo `H`, and the children of `(R, t)` are those of `R`, at the next residue. -/
def depthUnrolledFin (F : MonotonePolySystem V) {H : ℕ} (hH : 0 < H) :
    MonotonePolySystem (V × Fin H) where
  Monomial := fun p => F.Monomial p.1
  monomialFintype := fun p => F.monomialFintype p.1
  coeff := fun p k => F.coeff p.1 k
  coeff_nonneg := fun p k => F.coeff_nonneg p.1 k
  exponent := fun p k q => if q.2 = residueFin hH (p.2.val + 1) then F.exponent p.1 k q.1 else 0

omit [Fintype V] [DecidableEq V] in
/-- The exponents of `(R, t)` at the next residue are those of `R`. -/
theorem exponent_depthUnrolledFin_next (F : MonotonePolySystem V) {H : ℕ} (hH : 0 < H) (R : V)
    (t : Fin H) (k : F.Monomial R) :
    (fun S => (depthUnrolledFin F hH).exponent (R, t) k (S, residueFin hH (t.val + 1))) =
      F.exponent R k := by
  funext S
  change (if residueFin hH (t.val + 1) = residueFin hH (t.val + 1) then F.exponent R k S else 0) = _
  rw [if_pos rfl]

omit [Fintype V] [DecidableEq V] in
/-- The offspring law of `(R, t)` in the unrolled system, read at the next residue, is that of
`R`. -/
theorem offspringMeasure_depthUnrolledFin_preimage [Finite V] (F : MonotonePolySystem V) {H : ℕ}
    (hH : 0 < H)
    (R : V) (t : Fin H) (s : Set (V → ℕ)) :
    (depthUnrolledFin F hH).offspringMeasure (R, t)
        {y | (fun S => y (S, residueFin hH (t.val + 1))) ∈ s} = F.offspringMeasure R s := by
  rw [MonotonePolySystem.offspringMeasure_apply_eq_sum,
    MonotonePolySystem.offspringMeasure_apply_eq_sum]
  change ∑ k : F.Monomial R, ENNReal.ofReal (F.coeff R k) *
      Set.indicator {y : V × Fin H → ℕ | (fun S => y (S, residueFin hH (t.val + 1))) ∈ s} 1
        ((depthUnrolledFin F hH).exponent (R, t) k) =
    ∑ k : F.Monomial R, ENNReal.ofReal (F.coeff R k) * Set.indicator s 1 (F.exponent R k)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((depthUnrolledFin F hH).exponent (R, t) k ∈
      {y : V × Fin H → ℕ | (fun S => y (S, residueFin hH (t.val + 1))) ∈ s}) ↔
      F.exponent R k ∈ s := by
    change (fun S => (depthUnrolledFin F hH).exponent (R, t) k (S, residueFin hH (t.val + 1))) ∈ s ↔
      _
    rw [exponent_depthUnrolledFin_next]
  by_cases h : F.exponent R k ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hk.2 h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (hk.1 h')]

omit [Fintype V] [DecidableEq V] in
/-- The entry of the unrolled mean matrix from `p` to `q` is that of the system if the residue
of `q` follows that of `p`, and zero otherwise. -/
theorem meanMatrix_depthUnrolledFin (F : MonotonePolySystem V) {H : ℕ} (hH : 0 < H)
    (p q : V × Fin H) :
    (depthUnrolledFin F hH).meanMatrix p q =
      if q.2 = residueFin hH (p.2.val + 1) then F.meanMatrix p.1 q.1 else 0 := by
  change ∑ k : F.Monomial p.1, F.coeff p.1 k *
      ((if q.2 = residueFin hH (p.2.val + 1) then F.exponent p.1 k q.1 else 0 : ℕ) : ℝ) = _
  split_ifs with h
  · rfl
  · simp

omit [Fintype V] in
/-- The offspring measures of the unrolled system are probability measures when those of the
system are. -/
instance isProbabilityMeasure_offspringMeasure_depthUnrolledFin [Finite V]
    (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {H : ℕ} (hH : 0 < H) (p : V × Fin H) :
    IsProbabilityMeasure ((depthUnrolledFin F hH).offspringMeasure p) := by
  obtain ⟨R, t⟩ := p
  refine ⟨?_⟩
  have h := offspringMeasure_depthUnrolledFin_preimage F hH R t Set.univ
  have e : {y : V × Fin H → ℕ | (fun S => y (S, residueFin hH (t.val + 1))) ∈
      (Set.univ : Set (V → ℕ))} = Set.univ := Set.eq_univ_of_forall fun y => Set.mem_univ _
  rw [e] at h
  rw [h]
  exact measure_univ

omit [Fintype V] [DecidableEq V] in
/-- The mean matrix on `Fin (h + 1)` is that of the system unrolled modulo `h + 1`. -/
theorem meanMatrix_depthUnrolledFin_eq (F : MonotonePolySystem V) (h : ℕ) :
    (depthUnrolledFin F h.succ_pos).meanMatrix =
      ((depthUnrolledMod F (h + 1)).meanMatrix : Matrix (V × Fin (h + 1)) (V × Fin (h + 1)) ℝ) := by
  ext ⟨R, i⟩ ⟨S, k⟩
  rw [meanMatrix_depthUnrolledFin]
  have h1 := meanMatrix_depthUnrolledMod_apply (F := F) (H := h + 1) R S i k
  have e := eq_add_natCast_iff_residueFin (h := h) i k 1
  rw [Nat.cast_one] at e
  refine Eq.trans ?_ h1.symm
  split_ifs with h2 h3 h3
  · rfl
  · exact absurd (e.2 h2) h3
  · exact absurd (e.1 h3) h2
  · rfl

/-- The entry of the `n`-th power of the unrolled mean matrix from `(R, i)` to `(S, s)` is that from
`R` to `S` if `s` is the residue of `i + n`, and zero otherwise. -/
theorem meanMatrix_depthUnrolledFin_pow_apply (F : MonotonePolySystem V) {H : ℕ} (hH : 0 < H)
    (n : ℕ) (R S : V)
    (i s : Fin H) : ((depthUnrolledFin F hH).meanMatrix ^ n) (R, i) (S, s) =
      if s = residueFin hH (i.val + n) then (F.meanMatrix ^ n) R S else 0 := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  rw [meanMatrix_depthUnrolledFin_eq]
  refine (meanMatrix_depthUnrolledMod_pow_apply (F := F) (H := h + 1) n R S i s).trans ?_
  have e := eq_add_natCast_iff_residueFin (h := h) i s n
  split_ifs with h2 h3 h3
  · rfl
  · exact absurd (e.1 h2) h3
  · exact absurd (e.2 h3) h2
  · rfl

end MonotonePolySystem

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- **The offspring array of the unrolled system, read back, has the law of the offspring array of
the system.** Here the system `F` is probabilistic. -/
theorem map_forgetResidue [Finite V] (F : MonotonePolySystem V) [∀ R, IsProbabilityMeasure
    (F.offspringMeasure R)]
    {H : ℕ} (hH : 0 < H) :
    (offspringArrayLaw (depthUnrolledFin F hH).offspringMeasure).map (forgetResidue hH) =
      offspringArrayLaw F.offspringMeasure := by
  classical
  have hmeas : ∀ n : ℕ, Measurable
      (fun (η : (V × Fin H) × ℕ → (V × Fin H) → ℕ) (j : V × ℕ) (S : V) =>
        η ((j.1, residueFin hH n), j.2) (S, residueFin hH (n + 1))) := fun n =>
    measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun S =>
      (measurable_pi_apply (S, residueFin hH (n + 1))).comp
        (measurable_pi_apply ((j.1, residueFin hH n), j.2))
  have hlev : ∀ n : ℕ,
      (Measure.infinitePi fun j : (V × Fin H) × ℕ =>
        (depthUnrolledFin F hH).offspringMeasure j.1).map
        (fun (η : (V × Fin H) × ℕ → (V × Fin H) → ℕ) (j : V × ℕ) (S : V) =>
          η ((j.1, residueFin hH n), j.2) (S, residueFin hH (n + 1))) =
      Measure.infinitePi fun j : V × ℕ => F.offspringMeasure j.1 := by
    intro n
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply (hmeas n) (MeasurableSet.pi s.countable_toSet fun _ _ => ht _)]
    have hpre : (fun (η : (V × Fin H) × ℕ → (V × Fin H) → ℕ) (j : V × ℕ) (S : V) =>
          η ((j.1, residueFin hH n), j.2) (S, residueFin hH (n + 1))) ⁻¹' ((s : Set (V × ℕ)).pi t) =
        ((s.image fun j : V × ℕ => ((j.1, residueFin hH n), j.2) : Finset ((V × Fin H) × ℕ)) :
            Set ((V × Fin H) × ℕ)).pi
          (fun j' => {y : V × Fin H → ℕ |
            (fun S => y (S, residueFin hH ((residueFin hH n).val + 1))) ∈ t (j'.1.1, j'.2)}) := by
      ext η
      constructor
      · intro h j' hj'
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj')
        have h1 := h j (Finset.mem_coe.2 hj)
        change (fun S =>
          η ((j.1, residueFin hH n), j.2) (S, residueFin hH ((residueFin hH n).val + 1))) ∈
          t (j.1, j.2)
        rw [residueFin_succ]
        exact h1
      · intro h j hj
        have h1 : (fun S => η ((j.1, residueFin hH n), j.2)
            (S, residueFin hH ((residueFin hH n).val + 1))) ∈ t (j.1, j.2) :=
          h ((j.1, residueFin hH n), j.2)
            (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_coe.1 hj, rfl⟩))
        rw [residueFin_succ] at h1
        exact h1
    have hinj : Set.InjOn (fun j : V × ℕ => ((j.1, residueFin hH n), j.2)) (s : Set (V × ℕ)) :=
      fun a _ b _ hab => by
        have h1 : a.1 = b.1 := congrArg (fun x : (V × Fin H) × ℕ => x.1.1) hab
        have h2 : a.2 = b.2 := congrArg (fun x : (V × Fin H) × ℕ => x.2) hab
        exact Prod.ext h1 h2
    rw [hpre, Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet),
      Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact offspringMeasure_depthUnrolledFin_preimage F hH j.1 (residueFin hH n) (t j)
  have h1 := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => Measure.infinitePi fun j : (V × Fin H) × ℕ =>
      (depthUnrolledFin F hH).offspringMeasure j.1)
    (f := fun (n : ℕ) (η : (V × Fin H) × ℕ → (V × Fin H) → ℕ) (j : V × ℕ) (S : V) =>
      η ((j.1, residueFin hH n), j.2) (S, residueFin hH (n + 1))) hmeas
  simp only [hlev] at h1
  exact h1

omit [Fintype V] [DecidableEq V] in
/-- Almost surely, in the offspring array of the unrolled system every individual has children at
the next residue only. Here the system `F` is probabilistic. -/
theorem ae_forall_generationVector_depthUnrolledFin [Finite V] (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω' ∂offspringArrayLaw (depthUnrolledFin F hH).offspringMeasure,
      ∀ n (p : V × Fin H) (i : ℕ) (q : V × Fin H),
        q.2 ≠ residueFin hH (p.2.val + 1) → ω' n (p, i) q = 0 := by
  rw [ae_all_iff]; intro n
  rw [ae_all_iff]; intro p
  rw [ae_all_iff]; intro i
  have h : ∀ᵐ x ∂(depthUnrolledFin F hH).offspringMeasure p,
      ∀ q : V × Fin H, q.2 ≠ residueFin hH (p.2.val + 1) → x q = 0 := by
    rw [MonotonePolySystem.ae_offspringMeasure_iff]
    intro k _ q hq
    change (if q.2 = residueFin hH (p.2.val + 1) then F.exponent p.1 k q.1 else 0) = 0
    rw [if_neg hq]
  rw [← MultitypeGaltonWatson.map_offspring
    (μ := (depthUnrolledFin F hH).offspringMeasure) n p i] at h
  exact ae_of_ae_map ((measurable_pi_apply (p, i)).comp (measurable_pi_apply n)).aemeasurable h

end MultitypeGaltonWatson
