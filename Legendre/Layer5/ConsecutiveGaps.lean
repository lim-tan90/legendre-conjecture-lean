/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.Statements

/-! # Consecutive primes in the standard mathlib enumeration -/
@[expose] public section
namespace Legendre.Zeta
open Filter

/-- Replace the possibly nonconsecutive witness by the very next prime.
In mathlib the index starts at zero. -/
theorem nth_gap_of_primeGapBound {θ C : ℝ} (h : PrimeGapBound θ C) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime (n+1) : ℝ) - Nat.nth Nat.Prime n ≤ C * (Nat.nth Nat.Prime n : ℝ)^θ := by
  obtain ⟨P,hP⟩ := h
  filter_upwards [eventually_ge_atTop P] with n hn
  have hp := Nat.add_two_le_nth_prime n
  obtain ⟨q,hq,hl,hu⟩ := hP (Nat.nth Nat.Prime n) (by omega) (Nat.prime_nth_prime n)
  have hnq : Nat.nth Nat.Prime (n+1) ≤ q := by
    by_contra! he
    exact (not_le.mpr hl) (Nat.le_nth_of_lt_nth_succ he hq)
  exact le_trans (by gcongr) hu
end Legendre.Zeta
