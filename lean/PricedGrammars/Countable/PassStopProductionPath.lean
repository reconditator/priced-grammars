/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChainUniqueness
public import PricedGrammars.Countable.ProductionPathTwoSolvedCharges

/-!
# Along the pass productions, the production path's quantities are the pass/stop chain's

On the pass/stop chain `chain (fun _ => Bool) k` (rules `R_n`, production `false` the stop `a_n`,
production `true` the pass production `p_n`), read along the production path of the pass
productions (`R_n = n`, `p_n = true`), the three quantities of a production path are the chain's:
the share product `∏_{i<n} m(p_i)/c_i` is `β_n = ∏_{i<n} m(p_i)/k_i`; the pass resistance, its
charge off the path read at any vector `b`, is `ρ_n = γ(p_n)/(m(p_n)·β_n)` (the pass production
has no reference other than `R_{n+1}`); and the side conductance, a sum over the productions of
`R_n` other than `p_n`, is the stop conductance `g_n = β_n·m(a_n)/γ(a_n)`.

## Main results

* `CountableSkeleton.toReal_productionPathShareProduct_passStop`,
  `CountableSkeleton.toReal_productionPathResistance_passStop`,
  `CountableSkeleton.toReal_productionPathSideConductance_passStop` — at every reference counts
  `k`, charge `γ`, shares `m`, vector `b` and level `n`, the real parts of the three path
  quantities are `passStopShareProduct`, `passStopPassResistance` and `passStopStopConductance`.
* `CountableSkeleton.productionPathShareProduct_passStop`,
  `CountableSkeleton.productionPathResistance_passStop`,
  `CountableSkeleton.productionPathSideConductance_passStop` — the same as equalities in
  `[0, ∞]` (each path quantity is `ENNReal.ofReal` of the chain's), under what makes the path
  quantity finite: for the share product, finite pass shares and nonzero pass reference counts;
  for the pass resistance, nonzero pass shares; for the side conductance, the share product's
  hypotheses with a finite share and a positive charge at the stop.
* `CountableSkeleton.productionPath_passStop` — the three `[0, ∞]` identities together, under the
  pass/stop chain's standing hypotheses (nonzero pass reference counts, a positive charge,
  positive finite shares), at every vector `b` and level `n`.
* `CountableSkeleton.productionPathOffCharge_passStop` — the charge off the path of the pass
  production is its own charge, at every vector.

## Modeling decisions

* **Units.** The path quantities are in `[0, ∞]`, the chain's are real numbers; they are compared
  through `ENNReal.toReal` with no hypothesis, and through `ENNReal.ofReal` where the path
  quantity is finite. Where it is infinite (a zero reference count or share, an infinite share,
  a zero stop charge) the real reading is `0` on both sides, so the `toReal` identities hold
  there too but say nothing about the value `∞`.
* **The path.** The path is the identity on rules with the pass production at every level; no
  hypothesis makes it a production path (`IsProductionPath`): the three definitions are read
  whether or not every `k n true` is nonzero.
* **The stop's references.** `k n false` is arbitrary: nothing here asks the stop to be terminal,
  since none of the six quantities reads it.

## Scope

* Only the pass path of the pass/stop chain is treated; other production paths and other
  skeletons are not treated here.
* These are identities of definitions; no statement about solved charges is made here.
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable (k : ℕ → Bool → ℕ) (γ : ℕ → Bool → ℝ≥0) (m : ℕ → Bool → ℝ≥0∞)

/-- **The charge off the path of a pass production** is its own charge, at every vector `b`: the
pass production references no rule other than the next one. -/
theorem productionPathOffCharge_passStop (b : ℕ → ℝ≥0∞) (n : ℕ) :
    (chain (fun _ => Bool) k).productionPathOffCharge γ b (fun n => n) (fun _ => true) n =
      γ n true := by
  rw [productionPathOffCharge]
  convert add_zero (γ n true : ℝ≥0∞)
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS' := ((@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hS).1
  simp [hS']

/-- **The share product along the pass path is the chain's share product**, in real units. -/
theorem toReal_productionPathShareProduct_passStop (n : ℕ) :
    ((chain (fun _ => Bool) k).productionPathShareProduct m (fun n => n) (fun _ => true)
      n).toReal = passStopShareProduct k m n := by
  simp [productionPathShareProduct, passStopShareProduct, ENNReal.toReal_prod,
    ENNReal.toReal_div]

/-- **The pass resistance along the pass path is the chain's pass resistance**, in real units,
at every vector `b`. -/
theorem toReal_productionPathResistance_passStop (b : ℕ → ℝ≥0∞) (n : ℕ) :
    ((chain (fun _ => Bool) k).productionPathResistance γ m b (fun n => n) (fun _ => true)
      n).toReal = passStopPassResistance k γ m n := by
  rw [productionPathResistance, productionPathOffCharge_passStop, ENNReal.toReal_div,
    ENNReal.toReal_mul, toReal_productionPathShareProduct_passStop, passStopPassResistance]
  rfl

/-- The side sum of the pass path at level `n`, the productions of `R_n` other than the pass
production, is the stop's share over its charge. -/
theorem tsum_ite_passStop (n : ℕ) [∀ q : Bool, Decidable (q = true)] :
    (∑' q : (chain (fun _ => Bool) k).Production n,
      if q = true then 0 else m n q / (γ n q : ℝ≥0∞)) = m n false / (γ n false : ℝ≥0∞) := by
  rw [tsum_bool]
  simp

/-- **The side conductance along the pass path is the chain's stop conductance**, in real
units. -/
theorem toReal_productionPathSideConductance_passStop (n : ℕ) :
    ((chain (fun _ => Bool) k).productionPathSideConductance γ m (fun n => n) (fun _ => true)
      n).toReal = passStopStopConductance k γ m n := by
  rw [productionPathSideConductance]
  erw [tsum_ite_passStop]
  rw [ENNReal.toReal_mul, toReal_productionPathShareProduct_passStop, ENNReal.toReal_div,
    passStopStopConductance]
  rfl

variable {k γ m}

/-- The share product along the pass path is finite where every pass share is finite and every
pass reference count is nonzero. -/
theorem productionPathShareProduct_passStop_ne_top (hk1 : ∀ n, k n true ≠ 0)
    (hm : ∀ n, m n true ≠ ⊤) (n : ℕ) :
    (chain (fun _ => Bool) k).productionPathShareProduct m (fun n => n) (fun _ => true) n ≠ ⊤ :=
  ENNReal.prod_ne_top fun i _ =>
    ENNReal.div_ne_top (hm i) (by simpa [chain_mult_apply] using hk1 i)

/-- The share product along the pass path is nonzero where every pass share is nonzero. -/
theorem productionPathShareProduct_passStop_ne_zero (hm : ∀ n, m n true ≠ 0) (n : ℕ) :
    (chain (fun _ => Bool) k).productionPathShareProduct m (fun n => n) (fun _ => true) n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ =>
    ENNReal.div_ne_zero.mpr ⟨hm i, by simp⟩

/-- **The share product along the pass path is the chain's share product**, in `[0, ∞]`, where
every pass share is finite and every pass reference count nonzero. -/
theorem productionPathShareProduct_passStop (hk1 : ∀ n, k n true ≠ 0) (hm : ∀ n, m n true ≠ ⊤)
    (n : ℕ) :
    (chain (fun _ => Bool) k).productionPathShareProduct m (fun n => n) (fun _ => true) n =
      ENNReal.ofReal (passStopShareProduct k m n) := by
  rw [← toReal_productionPathShareProduct_passStop,
    ENNReal.ofReal_toReal (productionPathShareProduct_passStop_ne_top hk1 hm n)]

/-- **The pass resistance along the pass path is the chain's pass resistance**, in `[0, ∞]`, at
every vector `b`, where every pass share is nonzero. -/
theorem productionPathResistance_passStop (hm : ∀ n, m n true ≠ 0)
    (b : ℕ → ℝ≥0∞) (n : ℕ) :
    (chain (fun _ => Bool) k).productionPathResistance γ m b (fun n => n) (fun _ => true) n =
      ENNReal.ofReal (passStopPassResistance k γ m n) := by
  rw [← toReal_productionPathResistance_passStop, ENNReal.ofReal_toReal]
  rw [productionPathResistance, productionPathOffCharge_passStop]
  exact ENNReal.div_ne_top ENNReal.coe_ne_top
    (mul_ne_zero (hm n) (productionPathShareProduct_passStop_ne_zero hm n))

/-- **The side conductance along the pass path is the chain's stop conductance**, in `[0, ∞]`,
where every pass share is finite, every pass reference count nonzero, and the stop's share finite
and its charge positive. -/
theorem productionPathSideConductance_passStop (hk1 : ∀ n, k n true ≠ 0)
    (hm : ∀ n, m n true ≠ ⊤) {n : ℕ} (hmf : m n false ≠ ⊤) (hγ : 0 < γ n false) :
    (chain (fun _ => Bool) k).productionPathSideConductance γ m (fun n => n) (fun _ => true) n =
      ENNReal.ofReal (passStopStopConductance k γ m n) := by
  rw [← toReal_productionPathSideConductance_passStop, ENNReal.ofReal_toReal]
  rw [productionPathSideConductance]
  erw [tsum_ite_passStop]
  exact ENNReal.mul_ne_top (productionPathShareProduct_passStop_ne_top hk1 hm n)
    (ENNReal.div_ne_top hmf (by exact_mod_cast hγ.ne'))

/-- **Along the pass productions of a pass/stop chain, the production path's share product, pass
resistance and side conductance are the chain's share product, pass resistance and stop
conductance**, in `[0, ∞]`, at every vector `b` and every level `n`, under the chain's standing
hypotheses: nonzero pass reference counts, a positive charge, positive finite shares. -/
theorem productionPath_passStop (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) (b : ℕ → ℝ≥0∞) (n : ℕ) :
    (chain (fun _ => Bool) k).productionPathShareProduct m (fun n => n) (fun _ => true) n =
        ENNReal.ofReal (passStopShareProduct k m n) ∧
      (chain (fun _ => Bool) k).productionPathResistance γ m b (fun n => n) (fun _ => true) n =
        ENNReal.ofReal (passStopPassResistance k γ m n) ∧
      (chain (fun _ => Bool) k).productionPathSideConductance γ m (fun n => n) (fun _ => true)
          n = ENNReal.ofReal (passStopStopConductance k γ m n) :=
  ⟨productionPathShareProduct_passStop hk1 (fun i => (hm i true).2) n,
    productionPathResistance_passStop (fun i => (hm i true).1.ne') b n,
    productionPathSideConductance_passStop hk1 (fun i => (hm i true).2) (hm n false).2
      (hγ n false)⟩

end CountableSkeleton

end PricedGrammars
