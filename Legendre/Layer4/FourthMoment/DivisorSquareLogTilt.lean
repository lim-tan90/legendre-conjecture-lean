/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DivisorSquarePower

@[expose] public section
namespace Legendre.Density.Moment
open Real MeasureTheory Set Filter Topology

private theorem power_substitution {x : ℝ} (hx : 1 < x) (z : ℝ) :
    (∫ t in (1 : ℝ)..x, t^(z/log x-1)*(log t^3/π^2+3*divisorSquareCubicCoeff*log t^2)) =
      log x^4/π^2*(∫ u in (0 : ℝ)..1, exp (z*u)*u^3) +
        3*divisorSquareCubicCoeff*log x^3*(∫ u in (0 : ℝ)..1, exp (z*u)*u^2) := by
  let f := fun t : ℝ => log t/log x
  let df := fun t : ℝ => t⁻¹/log x
  let g := fun u : ℝ => log x^4/π^2*(exp (z*u)*u^3) +
    3*divisorSquareCubicCoeff*log x^3*(exp (z*u)*u^2)
  have hl := log_pos hx
  have hn (t : ℝ) (ht : t ∈ uIcc 1 x) : 0 < t :=
    zero_lt_one.trans_le ((uIcc_of_le hx.le ▸ ht : t ∈ Icc 1 x).1)
  have hd (t : ℝ) (ht : t ∈ uIcc 1 x) : HasDerivAt f (df t) t :=
    (hasDerivAt_log (hn t ht).ne').div_const _
  have hc : ContinuousOn df (uIcc 1 x) :=
    (continuousOn_id.inv₀ fun t ht => (hn t ht).ne').div_const _
  have hg : Continuous g := by unfold g; fun_prop
  have hs := intervalIntegral.integral_comp_mul_deriv hd hc hg
  rw [show f 1 = 0 by simp [f],show f x = 1 by simp [f,hl.ne']] at hs
  have hg₁ : Continuous (fun u : ℝ => log x^4/π^2*(exp (z*u)*u^3)) := by fun_prop
  have hg₂ : Continuous (fun u : ℝ =>
      3*divisorSquareCubicCoeff*log x^3*(exp (z*u)*u^2)) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hg₁.intervalIntegrable 0 1) (hg₂.intervalIntegrable 0 1),← hs]
  apply intervalIntegral.integral_congr
  intro t ht
  have hp := hn t ht
  simp only [Function.comp_apply,g,f,df]
  rw [Real.rpow_sub_one hp.ne',Real.rpow_def_of_pos hp,show log t*(z/log x) = z*(log t/log x) by ring]
  field_simp

/-- A logarithmically varying exponent interpolates between the harmonic
sum and tilted divisor-square measures. The same constant works for all real z. -/
theorem abs_divisorSquare_log_tilt :
    ∃ C : ℝ, 0 < C ∧ ∀ z x : ℝ, 1 < x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2*(n : ℝ)^(z/log x-1)) -
        (log x^4/π^2*(∫ u in (0 : ℝ)..1, exp (z*u)*u^3) +
          3*divisorSquareCubicCoeff*log x^3*(∫ u in (0 : ℝ)..1, exp (z*u)*u^2))| ≤
        C*max (exp z) 1*(1+log x)^2 := by
  obtain ⟨C,hC,h⟩ := abs_divisorSquare_power_sum_sub_integral
  refine ⟨C,hC,fun z x hx => ?_⟩
  have hl := log_pos hx
  have hh := h (z/log x) x hx.le
  rw [power_substitution hx,Real.rpow_def_of_pos (zero_lt_one.trans hx),
    mul_div_cancel₀ _ hl.ne'] at hh
  exact hh

end Legendre.Density.Moment
