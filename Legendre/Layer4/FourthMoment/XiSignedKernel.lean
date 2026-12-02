/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.XiSmallGammaShift

@[expose] public section
namespace Legendre.Density.GammaBounds

open Complex

/-- A signed horizontal shift preserves its height power even at arbitrary
imaginary shifts. The linear vertical loss is absorbed by the Gaussian. -/
theorem gammaSquareGaussianWeight_signed_bound {s w : ℂ} (hs : s.re = 1/2)
    (hw₁ : -(1/4 : ℝ) ≤ w.re) (hw₂ : w.re ≤ 1) :
    ‖gammaSquareGaussianWeight s w‖ ≤
      (Real.pi*gammaGaussianConstant)*(|s.im|/2+2)^w.re*Real.exp (-(w.im^2)/2) := by
  let a := s.re/2
  let b := (s.re+w.re)/2
  let t := s.im/2
  let v := (s.im+w.im)/2
  let K := 59+|Real.eulerMascheroniConstant|
  let G (x y : ℝ) := ‖Complex.Gamma ((x : ℂ)+(y : ℂ)*I)‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha : 1/8 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 3 := by dsimp [a]; linarith
  have hb : 1/8 ≤ b := by dsimp [b]; linarith
  have hb' : b ≤ 3 := by dsimp [b]; linarith
  have hpos (x y : ℝ) (hx : 1/8 ≤ x) : 0 < G x y := by
    apply norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos _)
    simp
    linarith
  have habs : |w.re| ≤ 1 := abs_le.mpr ⟨by linarith,hw₂⟩
  have hh := (le_abs_self _).trans (sharp_gamma_log_horizontal_signed a b t ha ha' hb hb')
  have hv := (le_abs_self _).trans (sharp_gamma_log_vertical b t v hb hb')
  have hsum : Real.log (G b v/G a t) ≤ K*(1+|w.im|)/2+(w.re/2)*Real.log (|t|+2) := by
    rw [Real.log_div (hpos b v hb).ne' (hpos a t ha).ne']
    have he₁ : b-a = w.re/2 := by dsimp [b,a]; ring
    have he₂ : v-t = w.im/2 := by dsimp [v,t]; ring
    rw [he₁,abs_div w.re 2,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    rw [he₂,abs_div w.im 2,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hv
    have h := mul_le_mul_of_nonneg_left habs hK
    change Real.log (G b t)-Real.log (G a t)-(w.re/2)*Real.log (|t|+2) ≤ K*(|w.re|/2) at hh
    change Real.log (G b v)-Real.log (G b t) ≤ K*(|w.im|/2) at hv
    linarith only [hh,hv,h]
  have hquot := Real.exp_le_exp.mpr hsum
  rw [Real.exp_log (div_pos (hpos b v hb) (hpos a t ha)),Real.exp_add,
    mul_comm (w.re/2),← Real.rpow_def_of_pos (by positivity : 0 < |t|+2)] at hquot
  have hcastA : ((a : ℂ)+(t : ℂ)*I) = s/2 := by
    apply Complex.ext <;> simp [a,t]
  have hcastB : ((b : ℂ)+(v : ℂ)*I) = (s+w)/2 := by
    apply Complex.ext <;> simp [b,v]
  have hPi : ‖((Real.pi : ℂ)^(-w/2))‖^2 ≤ Real.pi := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos,← Real.rpow_natCast,← Real.rpow_mul Real.pi_pos.le]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
      (show (-w / 2).re * ((2 : ℕ) : ℝ) ≤ (1 : ℝ) by simp; linarith)).trans_eq (Real.rpow_one _)
  have hΘ : (G b v/G a t)^2 ≤ Real.exp (K*(1+|w.im|))*(|t|+2)^w.re := by
    refine (pow_le_pow_left₀ (div_nonneg (hpos b v hb).le (hpos a t ha).le) hquot 2).trans_eq ?_
    rw [mul_pow,← Real.exp_nat_mul,← Real.rpow_natCast ((|t|+2)^(w.re/2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ |t|+2)]
    rw [show ((2 : ℕ) : ℝ)*(K*(1+|w.im|)/2) = K*(1+|w.im|) by norm_num; ring,
      show (w.re/2)*((2 : ℕ) : ℝ) = w.re by norm_num]
  have hGaussian :
      Real.exp (K*(1+|w.im|)+(w.re^2-w.im^2)) ≤
        gammaGaussianConstant*Real.exp (-(w.im^2)/2) := by
    apply le_trans _ (gaussian_linear_abs_bound K |w.re| w.im (abs_nonneg _) (by linarith))
    rw [sq_abs]
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg hK (show 0 ≤ 1+|w.im| by positivity)
    linarith only [h]
  have hexp : ‖Complex.exp (w^2)‖ = Real.exp (w.re^2-w.im^2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two,Complex.mul_re]
  rw [gammaSquareGaussianWeight,norm_mul,norm_pow,hexp,
    gammaReal_shift_quotient,norm_mul,mul_pow,norm_div,← hcastA,← hcastB]
  change ‖((Real.pi : ℂ)^(-w/2))‖^2*(G b v/G a t)^2*Real.exp (w.re^2-w.im^2) ≤ _
  calc
    _ ≤ Real.pi*(Real.exp (K*(1+|w.im|))*(|t|+2)^w.re)*Real.exp (w.re^2-w.im^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hPi hΘ (by positivity) Real.pi_pos.le) (by positivity)
    _ = (Real.pi*(|t|+2)^w.re)*Real.exp (K*(1+|w.im|)+(w.re^2-w.im^2)) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hGaussian
        (show 0 ≤ Real.pi*(|t|+2)^w.re by positivity)
      convert h using 1
      dsimp [t]
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring

end Legendre.Density.GammaBounds

namespace Legendre.Zeta

open Complex MeasureTheory Density.Moment

private theorem xi_shift_polynomial_bound_signed {c : ℝ} (hc : |c| ≤ 1) (u : ℝ) :
    (1+2*‖(c : ℂ)+(u : ℂ)*I‖)^4 ≤ 169*(1+u^2)^2 := by
  have he : ‖(c : ℂ)+(u : ℂ)*I‖ = ‖((|c| : ℝ) : ℂ)+(u : ℂ)*I‖ := by
    rw [Complex.norm_def,Complex.norm_def]
    congr 1
    rw [Complex.normSq_apply,Complex.normSq_apply]
    simp [← pow_two]
  rw [he]
  exact xi_shift_polynomial_bound (abs_nonneg c) hc u

/-- The normalized xi numerator has a signed height estimate from the left
quarter line to the original right line. -/
theorem xiSquareKernelWeight_signed_bound {s : ℂ} (hs : s.re = 1/2) (c u : ℝ)
    (hc₁ : -(1/4 : ℝ) ≤ c) (hc₂ : c ≤ 1) :
    ‖xiSquareKernelWeight s ((c : ℂ)+(u : ℂ)*I)‖ ≤
      (Real.pi*xiMellinConstant)*(|s.im|/2+2)^c*momentGaussian u := by
  let w := (c : ℂ)+(u : ℂ)*I
  have hwr : w.re = c := by simp [w]
  have hwi : w.im = u := by simp [w]
  have hg := Density.GammaBounds.gammaSquareGaussianWeight_signed_bound hs (hwr.symm ▸ hc₁)
    (hwr.symm ▸ hc₂)
  rw [hwr,hwi] at hg
  have hp := pow_le_pow_left₀ (norm_nonneg _) (xi_polynomial_shift_ratio_le hs w) 2
  rw [show ((1+2*‖w‖)^2)^2 = (1+2*‖w‖)^4 by ring] at hp
  have hpoly := hp.trans (xi_shift_polynomial_bound_signed (abs_le.mpr ⟨by linarith,hc₂⟩) u)
  rw [xiSquareKernelWeight,norm_mul,norm_pow]
  apply (mul_le_mul hpoly hg (norm_nonneg _) (by positivity)).trans
  have hk : 0 ≤ (Real.pi*Density.GammaBounds.gammaGaussianConstant)*(|s.im|/2+2)^c := by
    unfold Density.GammaBounds.gammaGaussianConstant
    positivity
  have h := mul_le_mul_of_nonneg_left (polynomial_gaussian_absorb u) (mul_nonneg (by norm_num : 0 ≤ (169 : ℝ)) hk)
  unfold xiMellinConstant
  convert h using 1 <;> ring

/-- A nonzero signed line retains the height exponent of its real part. -/
theorem xiMellinKernel_signed_line {s : ℂ} (hs : s.re = 1/2) (c u : ℝ)
    (hc₁ : -(1/4 : ℝ) ≤ c) (hc₂ : c ≤ 1) (hc₀ : c ≠ 0) :
    ‖xiMellinKernel s ((c : ℂ)+(u : ℂ)*I)‖ ≤
      (Real.pi*xiMellinConstant/|c|)*(|s.im|/2+2)^c*momentGaussian u := by
  let w := (c : ℂ)+(u : ℂ)*I
  have hw : |c| ≤ ‖w‖ := by simpa only [w,add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,
    mul_zero,zero_mul,sub_self,add_zero] using (Complex.abs_re_le_norm w)
  have h := xiSquareKernelWeight_signed_bound hs c u hc₁ hc₂
  rw [xiMellinKernel,norm_div]
  calc
    _ ≤ ‖xiSquareKernelWeight s w‖/|c| :=
      div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hc₀) hw
    _ ≤ ((Real.pi*xiMellinConstant)*(|s.im|/2+2)^c*momentGaussian u)/|c| :=
      div_le_div_of_nonneg_right h (abs_nonneg _)
    _ = _ := by ring

end Legendre.Zeta
