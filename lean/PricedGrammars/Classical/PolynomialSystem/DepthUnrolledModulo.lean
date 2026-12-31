/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.StopOutside
import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.Lumping
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers

/-!
# The system unrolled by depth modulo `H`

The system unrolled by depth modulo `H` has the pairs of a variable and a residue as its variables;
the monomials at residue `i` contain variables at residue `i + 1` only. This module defines it and
reads its iterates, mean matrix, walks and left fixed vectors from those of the system.

## Main definitions

* `depthUnrolledMod` — the system unrolled by depth modulo `H`.
* `readAtResidue` — the vector on the unrolled system that reads a vector `w` at the residue `r`.
* `depthUnrolledClass` — the pairs over a class at one value of cyclic class minus residue.
* `ofMatrix` — the linear polynomial system with a given nonnegative mean matrix.

## Main results

* `iterate_evalReal_depthUnrolledMod` — iterates of the unrolled system are iterates of the system.
* `meanMatrix_depthUnrolledMod_pow_apply` — the powers of its mean matrix.
* `spectralRadius_depthUnrolledMod_le` — spectral radius at most one is kept.
* `vecMul_pow_depthUnrolledMod` — a left fixed vector moves from residue to residue by the powers of
  the mean matrix.
* `dotProduct_readAtResidue` — the pairing of such a vector with the vector that reads `w` at `r` is
  `H` times the pairing of its values at the residue `r` with `w`.

## Modeling decisions

* The residue is an element of `ZMod H`, raised by one from a variable to those of its monomials.

## Scope

* The statements about the radius and the fixed vectors are for finitely many variables and `H ≠ 0`.

## Tags

depth residue, mean matrix, fixed vector
-/

@[expose] public section

open Matrix

namespace MonotonePolySystem

/-- **The system unrolled by depth modulo `H`.** The variable `(R, i)` is the variable `R` at the
depth residue `i` modulo `H`; its monomials are those of `R`, with the same coefficients and every
variable taken at the residue `i + 1`. -/
def depthUnrolledMod {V : Type*} (F : MonotonePolySystem V) (H : ℕ) :
    MonotonePolySystem (V × ZMod H) where
  Monomial p := F.Monomial p.1
  monomialFintype p := F.monomialFintype p.1
  coeff p k := F.coeff p.1 k
  coeff_nonneg p k := F.coeff_nonneg p.1 k
  exponent p k q := if q.2 = p.2 + 1 then F.exponent p.1 k q.1 else 0

section

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V) (H : ℕ) [NeZero H]

omit [DecidableEq V] in
/-- One step of the unrolled system at `(R, i)` is one step of the system at `R` from the values of
residue `i + 1`. -/
theorem evalReal_depthUnrolledMod (x : V × ZMod H → ℝ) (R : V) (i : ZMod H) :
    (depthUnrolledMod F H).evalReal x (R, i) = F.evalReal (fun S => x (S, i + 1)) R := by
  change ∑ k : F.Monomial R, F.coeff R k * ∏ q : V × ZMod H,
      x q ^ (if q.2 = i + 1 then F.exponent R k q.1 else 0) =
    ∑ k : F.Monomial R, F.coeff R k * ∏ S, x (S, i + 1) ^ F.exponent R k S
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [Finset.prod_eq_single (i + 1) (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

omit [DecidableEq V] in
/-- The `n`-th iterate of the unrolled system at `(R, i)` is the `n`-th iterate of the system at
`R`, started from the values of residue `i + n`. -/
theorem iterate_evalReal_depthUnrolledMod (x : V × ZMod H → ℝ) (n : ℕ) (R : V) (i : ZMod H) :
    (depthUnrolledMod F H).evalReal^[n] x (R, i) = F.evalReal^[n] (fun S => x (S, i + n)) R := by
  induction n generalizing R i with
  | zero => simp
  | succ n ih =>
    have e : i + 1 + (n : ZMod H) = i + ((n + 1 : ℕ) : ZMod H) := by push_cast; ring
    rw [Function.iterate_succ_apply', evalReal_depthUnrolledMod, Function.iterate_succ_apply']
    congr 1
    funext S
    rw [ih S (i + 1), e]

omit [Fintype V] [DecidableEq V] [NeZero H] in
/-- The entry of the mean matrix of the unrolled system from `(R, i)` to `(S, j)` is that from
`R` to `S` if `j = i + 1`, and zero otherwise. -/
theorem meanMatrix_depthUnrolledMod_apply (R S : V) (i j : ZMod H) :
    (depthUnrolledMod F H).meanMatrix (R, i) (S, j) = if j = i + 1 then F.meanMatrix R S else 0 :=
      by
  change ∑ k : F.Monomial R, F.coeff R k * ((if j = i + 1 then F.exponent R k S else 0 : ℕ) : ℝ) = _
  split_ifs with h
  · rfl
  · simp

omit [DecidableEq V] in
/-- The mean matrix of the unrolled system, applied to a vector `g`, is at `(R, i)` the mean
matrix applied to `g` at residue `i + 1`. -/
theorem meanMatrix_depthUnrolledMod_mulVec (g : V × ZMod H → ℝ) (R : V) (i : ZMod H) :
    ((depthUnrolledMod F H).meanMatrix *ᵥ g) (R, i) = (F.meanMatrix *ᵥ fun S => g (S, i + 1)) R :=
      by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single (i + 1)
    (fun j _ hj => by rw [meanMatrix_depthUnrolledMod_apply, if_neg hj, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), meanMatrix_depthUnrolledMod_apply, if_pos rfl]

/-- The `k`-th power of the mean matrix of the unrolled system, applied to a vector `g`, is at
`(R, i)` the `k`-th power of the mean matrix applied to `g` at residue `i + k`. -/
theorem meanMatrix_depthUnrolledMod_pow_mulVec (g : V × ZMod H → ℝ) (k : ℕ) (R : V) (i : ZMod H) :
    (((depthUnrolledMod F H).meanMatrix ^ k) *ᵥ g) (R, i) =
      ((F.meanMatrix ^ k) *ᵥ fun S => g (S, i + k)) R := by
  induction k generalizing g R i with
  | zero => simp
  | succ k ih =>
    have e : i + (k : ZMod H) + 1 = i + ((k + 1 : ℕ) : ZMod H) := by push_cast; ring
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, pow_succ, ← Matrix.mulVec_mulVec]
    congr 2
    funext S
    rw [meanMatrix_depthUnrolledMod_mulVec, e]

/-- The entry of the `k`-th power from `(R, i)` to `(S, j)` is that from `R` to `S` if `j = i +
k`, and zero otherwise. -/
theorem meanMatrix_depthUnrolledMod_pow_apply (k : ℕ) (R S : V) (i j : ZMod H) :
    ((depthUnrolledMod F H).meanMatrix ^ k) (R, i) (S, j) =
      if j = i + k then (F.meanMatrix ^ k) R S else 0 := by
  have hs : ∀ (A : Matrix (V × ZMod H) (V × ZMod H) ℝ) (p q : V × ZMod H),
      (A *ᵥ Pi.single q 1) p = A p q := fun A p q => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs' : ∀ (A : Matrix V V ℝ) (p q : V), (A *ᵥ Pi.single q 1) p = A p q := fun A p q => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hs ((depthUnrolledMod F H).meanMatrix ^ k) (R, i) (S, j),
    meanMatrix_depthUnrolledMod_pow_mulVec]
  split_ifs with h
  · rw [← hs' (F.meanMatrix ^ k) R S]
    congr 1
    funext T
    simp only [Pi.single_apply, Prod.mk.injEq, h, and_true]
  · have : (fun T : V => (Pi.single (S, j) 1 : V × ZMod H → ℝ) (T, i + k)) = 0 := by
      funext T
      simp only [Pi.single_apply, Prod.mk.injEq, Pi.zero_apply]
      rw [if_neg]
      exact fun hh => h hh.2.symm
    rw [this, Matrix.mulVec_zero, Pi.zero_apply]

/-- If a pair reaches another in the unrolled system, the variable of the first reaches the variable
of the second in the system. -/
theorem reachable_fst_of_depthUnrolledMod {p q : V × ZMod H}
    (h : Matrix.Reachable (depthUnrolledMod F H).meanMatrix p q) :
    Matrix.Reachable F.meanMatrix p.1 q.1 := by
  obtain ⟨R, i⟩ := p
  obtain ⟨S, j⟩ := q
  obtain ⟨k, hk, hpos⟩ := h
  rw [meanMatrix_depthUnrolledMod_pow_apply] at hpos
  split_ifs at hpos with hq
  · exact ⟨k, hk, hpos⟩
  · exact absurd hpos (lt_irrefl _)

/-- A positive entry of the `k`-th power from `R` to `S` gives, at every residue `i`, a positive
entry from `(R, i)` to `(S, i + k)`. -/
theorem meanMatrix_depthUnrolledMod_pow_pos {R S : V} {k : ℕ} (h : 0 < (F.meanMatrix ^ k) R S)
    (i : ZMod H) :
    0 < ((depthUnrolledMod F H).meanMatrix ^ k) (R, i) (S, i + k) := by
  rw [meanMatrix_depthUnrolledMod_pow_apply, if_pos rfl]; exact h

/-- Between pairs over one class of the system, reachability in the unrolled system is symmetric
when `H ≠ 0`. -/
theorem reachable_depthUnrolledMod_symm {C : Set V} (hC : F.meanMatrix.IsClass C) {p q : V × ZMod H}
    (hp : p.1 ∈ C) (hq : q.1 ∈ C) (h : Matrix.Reachable (depthUnrolledMod F H).meanMatrix p q) :
    Matrix.Reachable (depthUnrolledMod F H).meanMatrix q p := by
  have hM := F.meanMatrix_nonneg
  obtain ⟨R, i⟩ := p
  obtain ⟨S, j⟩ := q
  obtain ⟨a, ha, hpos⟩ := h
  rw [meanMatrix_depthUnrolledMod_pow_apply] at hpos
  split_ifs at hpos with hqa
  swap
  · exact absurd hpos (lt_irrefl _)
  obtain ⟨b, hb, hposb⟩ := hC.connected S hq R hp
  have hloop : 0 < (F.meanMatrix ^ (a + b)) R R := pow_add_apply_pos hM hpos hposb
  have hl : 0 < (F.meanMatrix ^ (b + (H - 1) * (a + b))) S R :=
    pow_add_apply_pos hM hposb (by
      rw [Nat.mul_comm]; exact pow_mul_apply_self_pos hM hloop _)
  have e : a + (b + (H - 1) * (a + b)) = H * (a + b) := by
    have hH : H - 1 + 1 = H := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne H))
    calc a + (b + (H - 1) * (a + b)) = (H - 1 + 1) * (a + b) := by ring
      _ = H * (a + b) := by rw [hH]
  have e' : (a : ZMod H) + ((b + (H - 1) * (a + b) : ℕ) : ZMod H) = 0 := by
    rw [← Nat.cast_add, e, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  refine ⟨b + (H - 1) * (a + b), by omega, ?_⟩
  rw [meanMatrix_depthUnrolledMod_pow_apply, if_pos]
  · exact hl
  · rw [hqa, add_assoc, e', add_zero]

/-- The mean matrix of the unrolled system intertwines with the mean matrix through the matrix
of the projection to the variable. -/
theorem meanMatrix_depthUnrolledMod_mul_submatrix_fst :
    (depthUnrolledMod F H).meanMatrix * (1 : Matrix V V ℝ).submatrix Prod.fst id =
      (1 : Matrix V V ℝ).submatrix Prod.fst id * F.meanMatrix := by
  ext ⟨R, i⟩ S
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single S (fun T _ hT => by simp [hT]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (i + 1)
      (fun j _ hj => by rw [meanMatrix_depthUnrolledMod_apply, if_neg hj, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
    meanMatrix_depthUnrolledMod_apply, if_pos rfl, if_pos rfl, mul_one]
  simp

/-- **The vector that reads `w` at the residue `r`**: at `(S, j)` it is `(M ^ d w)_S`, `d` the least
number of steps that carries the residue `j` to `r`. For `H = 0`, where the residues are the
integers, `d` is `|r - j|`. -/
noncomputable def readAtResidue (w : V → ℝ) (r : ZMod H) : V × ZMod H → ℝ :=
  fun p => ((F.meanMatrix ^ (r - p.2).val) *ᵥ w) p.1

omit [NeZero H] in
/-- The vector that reads a nonnegative `w` at a residue is nonnegative. -/
theorem readAtResidue_nonneg {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) (p : V × ZMod H) :
    0 ≤ readAtResidue F H w r p := by
  change 0 ≤ ∑ S, (F.meanMatrix ^ (r - p.2).val) p.1 S * w S
  exact Finset.sum_nonneg fun S _ =>
    mul_nonneg (Matrix.pow_apply_nonneg F.meanMatrix_nonneg _ _ _) (hw S)

omit [NeZero H] in
/-- At the residue `r` itself the vector that reads `w` at `r` is `w`. -/
theorem readAtResidue_self (w : V → ℝ) (r : ZMod H) (S : V) : readAtResidue F H w r (S, r) = w S :=
    by
  change ((F.meanMatrix ^ (r - r).val) *ᵥ w) S = w S
  rw [sub_self, ZMod.val_zero, pow_zero, Matrix.one_mulVec]

/-- The `k`-th power of the unrolled mean matrix, applied to the vector that reads `w` at `r`,
is at `(R, i)` the power `k + (r - (i + k))` of the mean matrix applied to `w`, the difference
taken as its representative below `H`. -/
theorem meanMatrix_depthUnrolledMod_pow_mulVec_readAtResidue (w : V → ℝ) (r : ZMod H) (k : ℕ)
    (R : V) (i : ZMod H) :
    (((depthUnrolledMod F H).meanMatrix ^ k) *ᵥ readAtResidue F H w r) (R, i) =
      ((F.meanMatrix ^ (k + (r - (i + k)).val)) *ᵥ w) R := by
  rw [meanMatrix_depthUnrolledMod_pow_mulVec, pow_add, ← Matrix.mulVec_mulVec]
  rfl

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V] (H : ℕ) [NeZero H]

omit [DecidableEq V] in
/-- The unrolled system of a probabilistic system is probabilistic. -/
theorem isProbabilistic_depthUnrolledMod (hF : F.IsProbabilistic) :
    (depthUnrolledMod F H).IsProbabilistic := by
  funext ⟨R, i⟩
  rw [evalReal_depthUnrolledMod]
  exact congrFun hF R

/-- If the mean matrix has spectral radius at most one, so has that of the unrolled system, when
`H ≠ 0`. -/
theorem spectralRadius_depthUnrolledMod_le
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) :
    spectralRadius ℂ ((depthUnrolledMod F H).meanMatrix.map Complex.ofReal) ≤ 1 := by
  rw [Matrix.spectralRadius_eq_of_lumping Prod.fst_surjective
    (depthUnrolledMod F H).meanMatrix_nonneg
    (meanMatrix_depthUnrolledMod_mul_submatrix_fst F H)]
  exact hrad

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The linear polynomial system of a nonnegative matrix `A`: the coordinate `R` is the polynomial
`∑ T, A R T Y_T`. -/
def ofMatrix (A : Matrix V V ℝ) (hA : ∀ i j, 0 ≤ A i j) : MonotonePolySystem V where
  Monomial _ := V
  monomialFintype _ := inferInstance
  coeff R T := A R T
  coeff_nonneg R T := hA R T
  exponent _ T := Pi.single T 1

/-- The mean matrix of `ofMatrix` of `A` is `A`. -/
theorem meanMatrix_ofMatrix {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    (ofMatrix A hA).meanMatrix = A := by
  funext R S
  change ∑ T : V, A R T * ((Pi.single T 1 : V → ℕ) S : ℝ) = A R S
  rw [Finset.sum_eq_single S (fun T _ hT => by rw [Pi.single_eq_of_ne hT.symm, Nat.cast_zero,
    mul_zero]) fun h => absurd (Finset.mem_univ S) h, Pi.single_eq_same, Nat.cast_one, mul_one]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {H : ℕ} [NeZero H]

/-- **The pairs over a class at one value of cyclic class minus residue**: the pairs `(S, i)` with
`S` in `C` and `φ S - i = s` modulo `h`. Here `h` divides `H`. -/
def depthUnrolledClass {C : Set V} {h : ℕ} (hdvd : h ∣ H) (φ : C → ZMod h) (s : ZMod h) :
    Set (V × ZMod H) :=
  {p | ∃ hp : p.1 ∈ C, φ ⟨p.1, hp⟩ - ZMod.castHom hdvd (ZMod h) p.2 = s}

/-- For `H ≠ 0` and a vector fixed on the left by the unrolled mean matrix, `m` steps of the mean
matrix carry its values at residue `j` to its values at residue `j + m`. -/
theorem vecMul_pow_depthUnrolledMod {ut : V × ZMod H → ℝ}
    (h : ut ᵥ* (depthUnrolledMod F H).meanMatrix = ut) (m : ℕ)
    (j : ZMod H) : (fun S => ut (S, j)) ᵥ* F.meanMatrix ^ m = fun S => ut (S, j + m) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have h1 : (fun S => ut (S, j)) ᵥ* F.meanMatrix = fun S => ut (S, j + 1) := by
      funext S
      rw [← congrFun h (S, j + 1)]
      change ∑ T, ut (T, j) * F.meanMatrix T S =
        ∑ p : V × ZMod H, ut p * (depthUnrolledMod F H).meanMatrix p (S, j + 1)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_eq_single j (fun i _ hi => by
          rw [meanMatrix_depthUnrolledMod_apply, if_neg fun he => hi (add_right_cancel he).symm,
            mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), meanMatrix_depthUnrolledMod_apply, if_pos rfl]
    rw [pow_succ', ← Matrix.vecMul_vecMul, h1, ih]
    funext S
    rw [Nat.cast_succ, add_assoc, add_comm (1 : ZMod H)]

/-- **A left fixed vector against the vector read at `r`**: `⟨ũ, w̃_r⟩ = H Σ_S ũ(S, r) w_S`, `w̃_r`
the vector that reads `w` at the residue `r`. Here `H ≠ 0` and `ũ` is fixed on the left by the
unrolled mean matrix. -/
theorem dotProduct_readAtResidue {ut : V × ZMod H → ℝ}
    (h : ut ᵥ* (depthUnrolledMod F H).meanMatrix = ut)
    (w : V → ℝ) (r : ZMod H) :
    ut ⬝ᵥ readAtResidue F H w r = H * ((fun S => ut (S, r)) ⬝ᵥ w) := by
  have e : ∀ j : ZMod H, ∑ S, ut (S, j) * readAtResidue F H w r (S, j) =
      (fun S => ut (S, r)) ⬝ᵥ w := fun j => by
    change (fun S => ut (S, j)) ⬝ᵥ (F.meanMatrix ^ (r - j).val *ᵥ w) = _
    rw [Matrix.dotProduct_mulVec, vecMul_pow_depthUnrolledMod h, ZMod.natCast_zmod_val,
      add_sub_cancel]
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp only [e, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [Fintype V] [DecidableEq V] in
/-- Stopping the system outside a set of variables and unrolling it by depth commute. -/
theorem depthUnrolledMod_stopOutside (L : Set V) (H : ℕ) :
    depthUnrolledMod (stopOutside F L) H = stopOutside (depthUnrolledMod F H) {p | p.1 ∈ L} := by
  classical
  unfold depthUnrolledMod stopOutside
  congr 1
  funext p k q
  change (if q.2 = p.2 + 1 then (if p.1 ∈ L then F.exponent p.1 k q.1 else 0) else 0) =
    if p.1 ∈ L then (if q.2 = p.2 + 1 then F.exponent p.1 k q.1 else 0) else 0
  split_ifs <;> rfl

end

end MonotonePolySystem
