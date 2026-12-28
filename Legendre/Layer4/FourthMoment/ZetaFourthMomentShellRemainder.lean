/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.ZetaFourthMomentCubicShell

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- The critical-line fourth moment on a high dyadic shell has an error
of logarithmic exponent seven halves. -/
theorem zeta_fourth_moment_shell_ingham_remainder :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ in T/2..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        (T*(Real.log T)^4)/(4*Real.pi^2)| ≤ C*T*(1+Real.log T)^(7/2 : ℝ) := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := zeta_fourth_moment_shell_cubic_remainder
  refine ⟨C,T₀,hC,hT₀,fun T hT => (h T hT).trans ?_⟩
  have ht : 1 ≤ T := by linarith
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (zero_le_one.trans ht))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Real.log_nonneg ht)) (by norm_num)

end Legendre.Zeta
