/-!
# Sample Theorem

This file contains sample theorems demonstrating basic proof techniques in Lean.
-/

namespace SampleTheorem

/-- For any natural number n, n + 0 = n. -/
theorem add_zero (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

/-- For any natural number n, 0 + n = n. -/
theorem zero_add (n : Nat) : 0 + n = n := by
  exact Nat.zero_add n

/-- Addition is commutative: a + b = b + a. -/
theorem add_comm (a b : Nat) : a + b = b + a := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    rw [Nat.succ_add, Nat.add_succ, ih]

/-- Addition is associative: (a + b) + c = a + (b + c). -/
theorem add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_add, Nat.succ_add, ih]

/-- If a ≤ b and b ≤ c, then a ≤ c (transitivity of ≤). -/
theorem le_trans_example (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  exact Nat.le_trans hab hbc

/-- For any natural number n, 0 ≤ n. -/
theorem zero_le (n : Nat) : 0 ≤ n := by
  exact Nat.zero_le n

/-- Simple proof by cases: for any natural number n, either n = 0 or n > 0. -/
theorem nat_zero_or_pos (n : Nat) : n = 0 ∨ n > 0 := by
  cases n with
  | zero => left; rfl
  | succ n => right; exact Nat.succ_pos n

/-- Multiplication by zero: n * 0 = 0. -/
theorem mul_zero (n : Nat) : n * 0 = 0 := by
  exact Nat.mul_zero n

/-- Zero times any number is zero: 0 * n = 0. -/
theorem zero_mul (n : Nat) : 0 * n = 0 := by
  exact Nat.zero_mul n

/-- The successor function is injective. -/
theorem succ_injective {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b := by
  injection h

end SampleTheorem
