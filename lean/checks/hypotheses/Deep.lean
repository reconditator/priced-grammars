import Book
/- Deep.lean -- for the planted cases only: a chain of three theorems, to show where the search for a clash ends. -/
namespace HY.Deep
/-- `Low n k`: a property that three theorems, one after another, carry from `0` to `3` -/
inductive Low (n : Nat) : Nat → Prop | mk (k : Nat) (h : n < 5) : Low n k
structure Zero (n : Nat) : Prop where of : Low n 0
structure One (n : Nat) : Prop where of : Low n 1
structure Two (n : Nat) : Prop where of : Low n 2
structure Three (n : Nat) : Prop where of : Low n 3
theorem one_of_zero {n : Nat} (h : Zero n) : One n := ⟨.mk _ (match h.of with | .mk _ h => h)⟩
theorem two_of_one {n : Nat} (h : One n) : Two n := ⟨.mk _ (match h.of with | .mk _ h => h)⟩
theorem three_of_two {n : Nat} (h : Two n) : Three n := ⟨.mk _ (match h.of with | .mk _ h => h)⟩
end HY.Deep
