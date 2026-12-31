/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.ZeroIncrement
public import Legendre.Layer5.Statements

/-!
# A finite short-interval criterion

Use the same good height at both endpoints so that the origin term cancels.
Only the left endpoint needs an allowance for the half-weight convention.
-/
@[expose] public section
namespace Legendre.Zeta

open Complex Set ArithmeticFunction

theorem halfWeightedPsi_re_bounds {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.theta x - Real.log x / 2 ≤ (halfWeightedPsi x).re ∧
    (halfWeightedPsi x).re ≤ Chebyshev.theta x + 2 * Real.sqrt x * Real.log x := by
  have hlo := Chebyshev.theta_le_psi x
  have hhi := Chebyshev.psi_sub_theta_le hx
  unfold halfWeightedPsi
  split
  · rename_i h
    have hm := vonMangoldt_le_log (n := ⌊x⌋₊)
    rw [h] at hm
    rw [sub_re, ofReal_re, ← ofReal_ofNat (n := 2), ← ofReal_div, ofReal_re]
    constructor <;> linarith [vonMangoldt_nonneg (n := ⌊x⌋₊)]
  · rw [sub_zero, ofReal_re]
    constructor <;> linarith [Real.log_nonneg hx]

/-- The explicit bound on the error at a single endpoint from Layer 3. -/
noncomputable def intervalPerronError (C H T σ x : ℝ) : ℝ :=
  perronErrorUpper x σ/T + C*(Real.log (H+6))^2*
    (x^(-(1/8 : ℝ))+(σ+1/8)*max (x^(-(1/8 : ℝ))) (x^σ)/T)

/-- A lower bound uniform in both endpoints, at a height chosen before x and h. -/
theorem exists_interval_theta_lower_bound : ∃ C > 0, ∀ H : ℝ, 7 ≤ H →
    ∃ T ∈ Ioo H (H+1), ∀ σ : ℝ, 1 < σ → ∀ x h : ℝ, 1 ≤ x → 0 ≤ h →
      h - intervalZeroMass x T * h - intervalPerronError C H T σ x -
        intervalPerronError C H T σ (x+h) - Real.log x / 2 -
        2 * Real.sqrt (x+h) * Real.log (x+h) ≤ Chebyshev.theta (x+h) - Chebyshev.theta x := by
  obtain ⟨C,hC,hf⟩ := exists_full_truncated_explicit_formula
  refine ⟨C,hC,fun H hH => ?_⟩
  obtain ⟨T,hT,ht⟩ := hf H hH
  refine ⟨T,hT,fun σ hσ x h hx hh => ?_⟩
  have hx' : 0 < x := by linarith
  have hy : 1 ≤ x+h := by linarith
  obtain ⟨E,hE,hb⟩ := ht σ hσ x hx'
  obtain ⟨F,hF,hc⟩ := ht σ hσ (x+h) (by linarith)
  have he := (le_abs_self E.re).trans ((abs_re_le_norm E).trans hb)
  have hf' := (neg_le_abs F.re).trans ((abs_re_le_norm F).trans hc)
  have hz := (le_abs_self _).trans ((abs_re_le_norm _).trans
    (norm_truncatedZeroSum_increment_le hx' hh T))
  rw [sub_re] at hz
  have hl := (halfWeightedPsi_re_bounds hx).1
  have hr := (halfWeightedPsi_re_bounds hy).2
  rw [hE, add_re, sub_re, sub_re, ofReal_re] at hl
  rw [hF, add_re, sub_re, sub_re, ofReal_re] at hr
  unfold intervalPerronError
  linarith only [hl,hr,hz,he,hf']

/-- A sufficient condition for a prime, valid at every real left endpoint.
The same C and choice of T work for all lengths and all σ > 1. -/
theorem exists_interval_prime_criterion : ∃ C > 0, ∀ H : ℝ, 7 ≤ H →
    ∃ T ∈ Ioo H (H+1), ∀ σ : ℝ, 1 < σ → ∀ x h : ℝ, 1 ≤ x → 0 ≤ h →
      intervalZeroMass x T * h + intervalPerronError C H T σ x +
        intervalPerronError C H T σ (x+h) + Real.log x / 2 +
        2 * Real.sqrt (x+h) * Real.log (x+h) < h → HasPrimeIn x h := by
  obtain ⟨C,hC,hf⟩ := exists_interval_theta_lower_bound
  refine ⟨C,hC,fun H hH => ?_⟩
  obtain ⟨T,hT,ht⟩ := hf H hH
  refine ⟨T,hT,fun σ hσ x h hx hh hsmall => ?_⟩
  apply hasPrimeIn_of_theta_gap (by linarith) hh
  linarith only [hsmall, ht σ hσ x h hx hh]

end Legendre.Zeta
