/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiFourthMomentShell
public import Legendre.Layer4.FourthMoment.DyadicMomentLimit

@[expose] public section
namespace Legendre.Zeta

open Complex Filter Density.Moment
open scoped Topology

/-- Ingham's leading asymptotic for the actual critical-line fourth moment. -/
theorem zeta_fourth_moment_ingham_limit :
    Tendsto (fun T : ℝ => (∫ t : ℝ in 0..T,
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/(T*(Real.log T)^4))
      atTop (𝓝 (1/(2*Real.pi^2))) := by
  obtain ⟨C,hC,hbound⟩ := zeta_fourth_moment_log_four
  have h := tendsto_integral_fourth_log_of_shell (zeta_critical_continuous.norm.pow 4)
    (fun t => pow_nonneg (norm_nonneg (riemannZeta ((1/2 : ℂ)+(t : ℂ)*I))) 4) hC (show 0 ≤ (1/(4*Real.pi^2) : ℝ) by positivity)
    hbound zeta_fourth_moment_shell_tendsto
  rw [show 2*(1/(4*Real.pi^2)) = (1/(2*Real.pi^2)) by ring] at h
  exact h

end Legendre.Zeta
