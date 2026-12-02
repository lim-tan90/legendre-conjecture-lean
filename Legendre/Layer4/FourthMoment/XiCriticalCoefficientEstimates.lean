/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalInterference
public import Legendre.Layer4.FourthMoment.DivisorPolynomialEnergy
public import Legendre.Layer4.CriticalPolynomialMean
public import Legendre.Layer4.FourthMoment.XiFourthMomentApproximationLimit

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- The total absolute mass of the critical coefficients has one logarithm. -/
theorem xiCriticalCoefficients_abs_mass_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ‖verticalCoefficients zetaSquareCoefficient (1/2) n‖) ≤
      2*√(M : ℝ)*(1+Real.log M) := by
  apply (Finset.sum_congr rfl (fun n (hn : n ∈ Finset.Icc 1 M) => ?_)).le.trans
    (sum_divisor_inv_sqrt_le M)
  rw [norm_verticalCoefficients _ _ (Finset.mem_Icc.mp hn).1,zetaSquareCoefficient,Complex.norm_natCast,
    Real.rpow_neg (Nat.cast_nonneg _),← Real.sqrt_eq_rpow,div_eq_mul_inv]

/-- The quarter-line energy has a cubic-logarithmic bound. -/
theorem xiQuarterEnergy_le (M : ℕ) (hM : 1 ≤ M) :
    coefficientEnergy (Finset.Icc 1 M) (verticalCoefficients zetaSquareCoefficient (1/4)) ≤
      2*√(M : ℝ)*(1+Real.log M)^3 := by
  unfold coefficientEnergy
  apply (Finset.sum_congr rfl (fun n (hn : n ∈ Finset.Icc 1 M) => ?_)).le.trans
    (sum_divisor_square_inv_sqrt_le M hM)
  rw [verticalCoefficients_square_div _ _ n (Finset.mem_Icc.mp hn).1,zetaSquareCoefficient,Complex.norm_natCast,
    show (2 : ℝ)*(1/4) = 1/2 by norm_num,← Real.sqrt_eq_rpow]

/-- The explicit mean-square error for the critical divisor polynomial has
three logarithms, independently of the interval endpoints. -/
theorem abs_xiCriticalPolynomial_mean_sub_energy_le (M : ℕ) (hM : 1 ≤ M) (A B : ℝ) :
    |(∫ t : ℝ in A..B, ‖xiCriticalPolynomial M t‖^2)-
      (B-A)*xiCriticalEnergy (Finset.Icc 1 M)| ≤
      (2*Real.pi+8)*(M : ℝ)*(1+Real.log M)^3 := by
  let a := verticalCoefficients zetaSquareCoefficient (1/2)
  let S := Finset.Icc 1 M
  let L := 1+Real.log M
  have hL : 1 ≤ L := by
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hM))
  have he : (∑ n ∈ S, (n : ℝ)*‖a n‖^2) = ∑ n ∈ S, (n.divisors.card : ℝ)^2 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    dsimp only [a]
    rw [verticalCoefficients_square_div _ _ n hn₀,zetaSquareCoefficient,Complex.norm_natCast,
      show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one,mul_comm,div_mul_cancel₀ _ hnR.ne']
  have hm := abs_integral_dirichletPolynomial_sub_diagonal_le_index_energy M a A B
  change |(∫ t : ℝ in A..B, ‖xiCriticalPolynomial M t‖^2)-
    (B-A)*xiCriticalEnergy S| ≤ 2*(Real.pi*(∑ n ∈ S, (n : ℝ)*‖a n‖^2)+(∑ n ∈ S, ‖a n‖)^2) at hm
  rw [he] at hm
  apply hm.trans
  have hs := Detector.Arithmetic.DivisorSquareMean.divisor_square_mean M
  change (∑ n ∈ S, (n.divisors.card : ℝ)^2) ≤ (M : ℝ)*L^3 at hs
  have hb := pow_le_pow_left₀ (Finset.sum_nonneg (fun n _ => norm_nonneg (a n)))
    (xiCriticalCoefficients_abs_mass_le M) 2
  change (∑ n ∈ S, ‖a n‖)^2 ≤ (2*√(M : ℝ)*L)^2 at hb
  have hP : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  have hM₀ : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  rw [mul_pow,mul_pow,Real.sq_sqrt hM₀] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  have hh := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  change 2*(Real.pi*(∑ n ∈ S, (n.divisors.card : ℝ)^2)+(∑ n ∈ S, ‖a n‖)^2) ≤
    (2*Real.pi+8)*(M : ℝ)*L^3
  nlinarith only [hb',hh]

/-- The interference upper bound for the divisor polynomial costs two logarithms. -/
theorem norm_integral_xiCriticalPhase_mul_polynomial_sq_log_two (M : ℕ)
    (T : ℝ) (hT : 0 < T) (hgap : ∀ t ∈ Icc (T/2) T, 1+2*Real.log M ≤ xiCriticalFrequency t) :
    ‖∫ t : ℝ in T/2..T, xiCriticalPhase t*(xiCriticalPolynomial M t)^2‖ ≤
      8*(M : ℝ)*(1+Real.log M)^2 := by
  apply (norm_integral_xiCriticalPhase_mul_polynomial_sq_le_absolute_mass M T hT hgap).trans
  have h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (xiCriticalCoefficients_abs_mass_le M) 2
  apply (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg M)]
  ring

end Legendre.Zeta
