/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalInterference
public import Legendre.Layer4.FourthMoment.DivisorPolynomialEnergy
public import Legendre.Layer4.FourthMoment.DirichletMixedMean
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

/-- The index budget of the critical divisor coefficients is cubic in the logarithm. -/
theorem xiCriticalIndexEnergy_le (M : ℕ) (hM : 1 ≤ M) :
    dirichletIndexEnergy M (verticalCoefficients zetaSquareCoefficient (1/2)) ≤
      (Real.pi+4)*(M : ℝ)*(1+Real.log M)^3 := by
  let a := verticalCoefficients zetaSquareCoefficient (1/2)
  let S := Finset.Icc 1 M
  let L := 1+Real.log M
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hM))
  have he : (∑ n ∈ S, (n : ℝ)*‖a n‖^2) = ∑ n ∈ S, (n.divisors.card : ℝ)^2 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    dsimp only [a]
    rw [verticalCoefficients_square_div _ _ n hn₀,zetaSquareCoefficient,Complex.norm_natCast,
      show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one,mul_comm,div_mul_cancel₀ _ hnR.ne']
  have hs : (∑ n ∈ S, (n.divisors.card : ℝ)^2) ≤ (M : ℝ)*L^3 :=
    Detector.Arithmetic.DivisorSquareMean.divisor_square_mean M
  have hb := pow_le_pow_left₀ (Finset.sum_nonneg (fun n _ => norm_nonneg (a n)))
    (xiCriticalCoefficients_abs_mass_le M) 2
  change (∑ n ∈ S, ‖a n‖)^2 ≤ (2*√(M : ℝ)*L)^2 at hb
  have hP : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg M)] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  change Real.pi*(∑ n ∈ S, (n : ℝ)*‖a n‖^2)+(∑ n ∈ S, ‖a n‖)^2 ≤
    (Real.pi+4)*(M : ℝ)*L^3
  rw [he]
  exact (add_le_add (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) hb').trans_eq (by ring)

/-- Moving to the quarter line increases the index budget by at most
the square root of the polynomial length. -/
theorem xiQuarterIndexEnergy_le (M : ℕ) :
    dirichletIndexEnergy M (verticalCoefficients zetaSquareCoefficient (1/4)) ≤
      (M : ℝ)^(1/2 : ℝ)*dirichletIndexEnergy M (verticalCoefficients zetaSquareCoefficient (1/2)) := by
  let a := verticalCoefficients zetaSquareCoefficient (1/4)
  let b := verticalCoefficients zetaSquareCoefficient (1/2)
  let R := (M : ℝ)^(1/4 : ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 M) : ‖a n‖ ≤ ‖((R : ℝ) : ℂ)*b n‖ := by
    obtain ⟨hn₀,hnM⟩ := Finset.mem_Icc.mp hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
    have he : ‖a n‖ = (n : ℝ)^(1/4 : ℝ)*‖b n‖ := by
      dsimp only [a,b]
      rw [norm_verticalCoefficients _ _ hn₀,norm_verticalCoefficients _ _ hn₀]
      rw [mul_left_comm,← Real.rpow_add hnR,show (1/4 : ℝ)+ -(1/2) = -(1/4) by norm_num]
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnR.le (by exact_mod_cast hnM) (by norm_num))
      (norm_nonneg _)
  have h := dirichletIndexEnergy_mono M a (fun n => (R : ℂ)*b n) hpoint
  rw [dirichletIndexEnergy_scale] at h
  have hr : R^2 = (M : ℝ)^(1/2 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [hr] at h
  exact h

/-- The diagonal pairing of quarter-line and critical divisor
coefficients costs one quarter power and three logarithms. -/
theorem xiQuarterCritical_abs_pairing_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, ‖verticalCoefficients zetaSquareCoefficient (1/4) n‖*
      ‖verticalCoefficients zetaSquareCoefficient (1/2) n‖) ≤
      4*(M : ℝ)^(1/4 : ℝ)*(1+Real.log M)^3 := by
  have h := sum_divisor_square_rpow_neg_le M hM (p := 3/4) (by norm_num) (by norm_num)
  rw [show (1 : ℝ)-3/4 = 1/4 by norm_num] at h
  refine (Finset.sum_congr rfl (fun n hn => ?_)).le.trans (h.trans_eq (by ring))
  have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  rw [norm_verticalCoefficients _ _ hn₀,norm_verticalCoefficients _ _ hn₀,
    zetaSquareCoefficient,Complex.norm_natCast]
  calc
    _ = (n.divisors.card : ℝ)^2*((n : ℝ)^(-(1/4 : ℝ))*(n : ℝ)^(-(1/2 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hnR,show -(1/4 : ℝ)+(- (1/2)) = -(3/4) by norm_num]

/-- The explicit mean-square error for the critical divisor polynomial has
three logarithms, independently of the interval endpoints. -/
theorem abs_xiCriticalPolynomial_mean_sub_energy_le (M : ℕ) (hM : 1 ≤ M) (A B : ℝ) :
    |(∫ t : ℝ in A..B, ‖xiCriticalPolynomial M t‖^2)-
      (B-A)*xiCriticalEnergy (Finset.Icc 1 M)| ≤
      (2*Real.pi+8)*(M : ℝ)*(1+Real.log M)^3 := by
  let a := verticalCoefficients zetaSquareCoefficient (1/2)
  have h := abs_integral_dirichletPolynomial_sub_diagonal_le_index_energy M a A B
  change |(∫ t : ℝ in A..B, ‖xiCriticalPolynomial M t‖^2)-
    (B-A)*xiCriticalEnergy (Finset.Icc 1 M)| ≤ 2*dirichletIndexEnergy M a at h
  exact h.trans ((mul_le_mul_of_nonneg_left (xiCriticalIndexEnergy_le M hM) (by norm_num)).trans_eq
    (by ring))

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
