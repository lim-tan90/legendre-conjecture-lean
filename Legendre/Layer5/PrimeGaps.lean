/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer5.VinogradovKorobov
public import Legendre.Layer5.PowerIntervals
public import Legendre.Layer5.ConsecutiveGaps

/-!
# Prime existence and consecutive gaps at exponent 17/30 + ε

These are normalized exponent consequences. The proof uses the modern
density input and does not reconstruct the historical arguments.
-/
@[expose] public section
namespace Legendre.Zeta
open Filter

theorem guthMaynard_prime_intervals : ShortIntervalStatement (17/30) :=
  guthMaynard_of_logLogZeroFree logLogZeroFree

theorem guthMaynard_consecutive_gaps (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime (n+1) : ℝ) - Nat.nth Nat.Prime n ≤
      (Nat.nth Nat.Prime n : ℝ)^(17/30+ε) := by
  simpa only [one_mul] using nth_gap_of_primeGapBound
    (primeGapBound_of_hasPrimeInShortInterval (guthMaynard_prime_intervals ε hε))

theorem huxley_prime_intervals : HuxleyPaper :=
  huxleyPaper_of_logLogZeroFree logLogZeroFree

theorem ingham58_prime_intervals : Ingham58Paper :=
  (inghamPapers_of_logLogZeroFree logLogZeroFree).1

theorem ingham577_prime_intervals : Ingham577Paper :=
  (inghamPapers_of_logLogZeroFree logLogZeroFree).2

theorem hoheisel_prime_intervals : HoheiselPaper :=
  shortIntervalStatement_mono (by norm_num : (17:ℝ)/30 ≤ 32999/33000) guthMaynard_prime_intervals

end Legendre.Zeta
