/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Legendre.Layer5

/-! Independent tests of the public Layer 5 conclusions and endpoint conventions. -/
namespace Legendre.Tests
open Filter

theorem layer5_real_interval (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x+x^(17/30+ε) := by
  simpa only [HasPrimeInShortInterval,HasPrimeIn,one_mul] using
    Zeta.guthMaynard_prime_intervals ε hε

theorem layer5_successive_primes (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.nth Nat.Prime (n+1) : ℝ) - Nat.nth Nat.Prime n ≤
        (Nat.nth Nat.Prime n : ℝ)^(17/30+ε) :=
  eventually_atTop.mp (Zeta.guthMaynard_consecutive_gaps ε hε)

theorem layer5_coarse_exponents : Hoheisel ∧ Ingham58 ∧ Ingham577 ∧ Huxley :=
  ⟨hoheiselPaper_iff.mp Zeta.hoheisel_prime_intervals,ingham58Paper_iff.mp Zeta.ingham58_prime_intervals,
    ingham577Paper_iff.mp Zeta.ingham577_prime_intervals,huxleyPaper_iff.mp Zeta.huxley_prime_intervals⟩

theorem layer5_zero_length (x T : ℝ) (hx : 0 < x) :
    ‖Zeta.truncatedZeroSum (x+0) T - Zeta.truncatedZeroSum x T‖ ≤ 0 := by
  simpa only [mul_zero] using Zeta.norm_truncatedZeroSum_increment_le hx le_rfl T

end Legendre.Tests
