/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DivisorSquareLogTilt
public import Legendre.Layer4.FourthMoment.XiCriticalCoefficientEstimates

@[expose] public section
namespace Legendre.Zeta
open Density Density.Moment Real

/-- The critical index energy, with its leading coefficient. -/
theorem xiCriticalIndexEnergy_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      |dirichletIndexEnergy M (verticalCoefficients zetaSquareCoefficient (1/2)) -
        (M : ℝ)*log M^3/π| ≤ C*M*(1+log M)^2 := by
  obtain ⟨C,hC,h⟩ := abs_divisorSquare_sum_sub_main
  refine ⟨π*C+4,by positivity,fun M hM => ?_⟩
  let a := verticalCoefficients zetaSquareCoefficient (1/2)
  let S := Finset.Icc 1 M
  have he : (∑ n ∈ S, (n : ℝ)*‖a n‖^2) = ∑ n ∈ S, (n.divisors.card : ℝ)^2 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    unfold a
    rw [verticalCoefficients_square_div _ _ n (Finset.mem_Icc.mp hn).1,
      zetaSquareCoefficient,Complex.norm_natCast,show (2 : ℝ)*(1/2) = 1 by norm_num,rpow_one]
    field_simp
  have ht := h M (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at ht
  have hb := pow_le_pow_left₀ (Finset.sum_nonneg fun n (_ : n ∈ S) => norm_nonneg (a n))
    (xiCriticalCoefficients_abs_mass_le M) 2
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg M)] at hb
  have hm := mul_le_mul_of_nonneg_left ht pi_pos.le
  rw [← abs_of_pos pi_pos,← abs_mul,abs_of_pos pi_pos] at hm
  have ha : |(∑ n ∈ S, ‖a n‖)^2| ≤ 2^2*(M : ℝ)*(1+log M)^2 := by
    rwa [abs_of_nonneg (sq_nonneg _)]
  change |π*(∑ n ∈ S, (n : ℝ)*‖a n‖^2)+(∑ n ∈ S, ‖a n‖)^2 - _| ≤ _
  rw [he]
  convert (abs_add_le _ _).trans (add_le_add hm ha) using 1
  · congr 1
    unfold S
    field_simp
    ring
  · ring

/-- Real part corresponding to the energy exponent z/log M − 1. -/
noncomputable def divisorShift (M : ℕ) (z : ℝ) := (1-z/log M)/2

/-- The first two terms of the energy for a logarithmic displacement
to either side of the critical line. -/
noncomputable def shiftedDivisorMain (M : ℕ) (z : ℝ) :=
  log M^4/π^2*(∫ u in (0 : ℝ)..1, exp (z*u)*u^3) +
    3*divisorSquareCubicCoeff*log M^3*(∫ u in (0 : ℝ)..1, exp (z*u)*u^2)

theorem shiftedDivisorEnergy_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ) (M : ℕ), 1 < M →
      |coefficientEnergy (Finset.Icc 1 M)
        (verticalCoefficients zetaSquareCoefficient (divisorShift M z)) -
        shiftedDivisorMain M z| ≤ C*max (exp z) 1*(1+log M)^2 := by
  obtain ⟨C,hC,h⟩ := abs_divisorSquare_log_tilt
  refine ⟨C,hC,fun z M hM => ?_⟩
  have ht := h z M (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at ht
  unfold shiftedDivisorMain
  convert ht using 3
  unfold coefficientEnergy
  apply Finset.sum_congr rfl
  intro n hn
  rw [verticalCoefficients_square_div _ _ n (Finset.mem_Icc.mp hn).1,zetaSquareCoefficient,
    Complex.norm_natCast,show 2*divisorShift M z = -(z/log M-1) by unfold divisorShift; ring,
    rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul]

private theorem shifted_index_le (M : ℕ) (hM : 1 < M) (z : ℝ) :
    dirichletIndexEnergy M (verticalCoefficients zetaSquareCoefficient (divisorShift M z)) ≤
      max (exp z) 1*dirichletIndexEnergy M (verticalCoefficients zetaSquareCoefficient (1/2)) := by
  let a := verticalCoefficients zetaSquareCoefficient (divisorShift M z)
  let b := verticalCoefficients zetaSquareCoefficient (1/2)
  let R := max (exp z) 1
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  have hL := log_pos (show (1 : ℝ) < M by exact_mod_cast hM)
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 M) : ‖a n‖ ≤ ‖(√R : ℂ)*b n‖ := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    have hp : (0 : ℝ) < n := by exact_mod_cast h₁
    have hl := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast h₁)
    have hm := log_le_log hp (show (n : ℝ) ≤ M by exact_mod_cast h₂)
    have hh : (n : ℝ)^(z/log M) ≤ R := by
      rw [rpow_def_of_pos hp,← mul_div_assoc]
      rcases le_total 0 z with hz|hz
      · apply le_trans _ (le_max_left _ _)
        rw [exp_le_exp,div_le_iff₀ hL,mul_comm z]
        exact mul_le_mul_of_nonneg_right hm hz
      · apply le_trans _ (le_max_right _ _)
        exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hl hz) hL.le)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hR]
    unfold a b
    rw [verticalCoefficients_square_div _ _ _ h₁,verticalCoefficients_square_div _ _ _ h₁,
      show 2*divisorShift M z = 1-z/log M by unfold divisorShift; ring,
      show (2 : ℝ)*(1/2) = 1 by norm_num,rpow_sub hp,rpow_one,div_div_eq_mul_div,mul_div_assoc]
    rw [mul_comm _ ((n : ℝ)^(z/log M)/n),← mul_div_assoc,div_mul_eq_mul_div]
    gcongr
  have h := dirichletIndexEnergy_mono M a (fun n => (√R : ℂ)*b n) hpoint
  rw [dirichletIndexEnergy_scale,sq_sqrt hR] at h
  exact h

/-- For translated intervals of length at least M(1+log M), both
logarithmic terms survive the off-diagonal error. -/
theorem shiftedDivisorPolynomial_mean_two_terms :
    ∃ C : ℝ, 0 < C ∧ ∀ (z A H : ℝ) (M : ℕ), 1 < M → M*(1+log M) ≤ H →
      |(∫ t in A..A+H, ‖dirichletPolynomial M
        (verticalCoefficients zetaSquareCoefficient (divisorShift M z)) t‖^2) -
        H*shiftedDivisorMain M z| ≤ C*max (exp z) 1*H*(1+log M)^2 := by
  obtain ⟨C,hC,h⟩ := shiftedDivisorEnergy_asymptotic
  refine ⟨2*(π+4)+C,by positivity,fun z A H M hM hH => ?_⟩
  let a := verticalCoefficients zetaSquareCoefficient (divisorShift M z)
  have hl := log_pos (show (1 : ℝ) < M by exact_mod_cast hM)
  have hp : 0 ≤ H := le_trans (by positivity) hH
  have hr : 0 ≤ max (exp z) 1 := by positivity
  have hm := abs_integral_dirichletPolynomial_sub_diagonal_le_index_energy M a A (A+H)
  rw [add_sub_cancel_left] at hm
  have hi := (shifted_index_le M hM z).trans
    (mul_le_mul_of_nonneg_left (xiCriticalIndexEnergy_le M hM.le) hr)
  have he := hm.trans (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2))
  have ht := mul_le_mul_of_nonneg_left (h z M hM) hp
  rw [← abs_of_nonneg hp,← abs_mul,mul_sub,abs_of_nonneg hp] at ht
  apply ((abs_sub_le _ _ _).trans (add_le_add he ht)).trans
  have hh := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ 2*(π+4)*max (exp z) 1*(1+log M)^2 by positivity)
  linarith only [hh]

theorem shiftedDivisorMain_zero (M : ℕ) :
    shiftedDivisorMain M 0 = log M^4/(4*π^2) + divisorSquareCubicCoeff*log M^3 := by
  norm_num [shiftedDivisorMain,integral_pow]
  ring

/-- At zero shift this recovers both coefficients of the arithmetic diagonal. -/
theorem xiCriticalPolynomial_mean_two_terms :
    ∃ C : ℝ, 0 < C ∧ ∀ (A H : ℝ) (M : ℕ), 1 < M → M*(1+log M) ≤ H →
      |(∫ t in A..A+H, ‖xiCriticalPolynomial M t‖^2) -
        H*(log M^4/(4*π^2)+divisorSquareCubicCoeff*log M^3)| ≤ C*H*(1+log M)^2 := by
  obtain ⟨C,hC,h⟩ := shiftedDivisorPolynomial_mean_two_terms
  refine ⟨C,hC,fun A H M hM hH => ?_⟩
  have hh := h 0 A H M hM hH
  simp only [shiftedDivisorMain_zero,divisorShift,zero_div,sub_zero,exp_zero,max_self,mul_one] at hh
  exact hh

end Legendre.Zeta
