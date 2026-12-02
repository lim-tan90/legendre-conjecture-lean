/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiSignedKernel
public import Legendre.Layer4.FourthMoment.GaussianStripResidue
public import Legendre.Layer4.XiFiniteMellin

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

private theorem finiteMellin_norm_left (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 1 ≤ n) (w : ℂ) (hw : -(1/4 : ℝ) ≤ w.re) :
    ‖finiteMellin S a w‖ ≤ ∑ n ∈ S, ‖a n‖*(n : ℝ)^(1/4 : ℝ) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hS n hn
  have hn₀ : 0 < n := hS n hn
  rw [norm_div,norm_natCast_cpow_of_pos hn₀,div_eq_mul_inv,← Real.rpow_neg (by positivity : (0 : ℝ) ≤ n)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hw])) (norm_nonneg _)

theorem xiSquareKernelWeight_zero {s : ℂ} (hs : s.re = 1/2) :
    xiSquareKernelWeight s 0 = 1 := by
  have hs₀ : s ≠ 0 := by intro he; simp [he] at hs
  have hs₁ : s-1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re (sub_eq_zero.mp he)
    rw [hs,one_re] at h
    norm_num at h
  have hg := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith only [hs])
  simp [xiSquareKernelWeight,Density.GammaBounds.gammaSquareGaussianWeight,hs₀,hs₁,hg]

/-- Shifting the finite normalized contour past zero gives the unsmoothed
Dirichlet sum and an explicit integral on the left line. -/
theorem xiSquareIntegralTerm_sum_left {s : ℂ} (hs : s.re = 1/2) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) :
    (∑ n ∈ S, xiSquareIntegralTerm s n) =
      (∑ n ∈ S, LSeries.term zetaSquareCoefficient s n)+
      (2*(Real.pi : ℂ))⁻¹*
        ∫ u : ℝ, xiFiniteKernel s S (LSeries.term zetaSquareCoefficient s)
          (((-(1/4) : ℝ) : ℂ)+u*I) := by
  let a := LSeries.term zetaSquareCoefficient s
  let F := fun w => xiSquareKernelWeight s w*finiteMellin S a w
  let X := |s.im|/2+2
  let C := Real.pi*xiMellinConstant*X
  let B := ∑ n ∈ S, ‖a n‖*(n : ℝ)^(1/4 : ℝ)
  have hX : 1 ≤ X := by dsimp [X]; linarith only [abs_nonneg s.im]
  have hA : ∀ z : ℂ, -(1/4 : ℝ) ≤ z.re → z.re ≤ 1 → AnalyticAt ℂ F z := by
    intro z hz _
    have he : 0 < (s+z).re := by rw [add_re,hs]; linarith only [hz]
    exact (xiSquareKernelWeight_analytic he).mul (finiteMellin_analytic S a hS z)
  have hB (x : ℝ) (hx : x ∈ Icc (-(1/4 : ℝ)) 1) (u : ℝ) :
      ‖F ((x : ℂ)+u*I)‖ ≤ C*B*Real.exp (-(u^2)/4) := by
    have hK := xiSquareKernelWeight_signed_bound hs x u hx.1 hx.2
    have hpow : X^x ≤ X := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX hx.2
    have hKb : ‖xiSquareKernelWeight s ((x : ℂ)+u*I)‖ ≤ C*momentGaussian u := by
      apply hK.trans
      apply mul_le_mul_of_nonneg_right _ (momentGaussian_pos u).le
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg Real.pi_pos.le xiMellinConstant_pos.le)
    have hw : -(1/4 : ℝ) ≤ ((x : ℂ)+u*I).re := by simpa using hx.1
    have hM := finiteMellin_norm_left S a hS ((x : ℂ)+u*I) hw
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg Real.pi_pos.le xiMellinConstant_pos.le)
      (zero_le_one.trans hX)
    have he := mul_le_mul hKb hM (norm_nonneg _) (mul_nonneg hC (momentGaussian_pos u).le)
    change ‖xiSquareKernelWeight s ((x : ℂ)+u*I)*finiteMellin S a ((x : ℂ)+u*I)‖ ≤ _
    rw [norm_mul]
    simpa only [C,B,momentGaussian,mul_right_comm] using he
  have h := gaussian_strip_vertical_sub_residue F (-(1/4)) 1 (C*B) (by norm_num) zero_lt_one hA hB
  have hF0 : F 0 = ∑ n ∈ S, a n := by
    simp [F,finiteMellin,xiSquareKernelWeight_zero hs]
  have hpoint (w : ℂ) : F w/w = xiFiniteKernel s S a w := by
    dsimp only [F,xiFiniteKernel,xiMellinKernel]
    ring
  simp_rw [hpoint,hF0,Complex.ofReal_one] at h
  rw [xiSquareIntegralTerm_sum hs S]
  change (2*(Real.pi : ℂ))⁻¹*(∫ u : ℝ, xiFiniteKernel s S a (1+u*I)) = _
  rw [sub_eq_iff_eq_add.mp h,mul_add]
  have hπ : (2*(Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc,inv_mul_cancel₀ hπ,one_mul]

/-- For vertical evaluation the residue is the actual critical Dirichlet polynomial. -/
theorem xiSquareIntegralTerm_sum_sub_critical_polynomial (t : ℝ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) :
    let s : ℂ := (1/2 : ℂ)+t*I
    (∑ n ∈ S, xiSquareIntegralTerm s n) -
      subsetPolynomial S (verticalCoefficients zetaSquareCoefficient (1/2)) t =
      (2*(Real.pi : ℂ))⁻¹*
        ∫ u : ℝ, xiMellinKernel s (((-(1/4) : ℝ) : ℂ)+u*I)*
          subsetPolynomial S (verticalCoefficients zetaSquareCoefficient (1/4)) (t+u) := by
  dsimp only
  rw [xiSquareIntegralTerm_sum_left (by simp) S hS]
  have hpoly : (∑ n ∈ S, LSeries.term zetaSquareCoefficient ((1/2 : ℂ)+t*I) n) =
      subsetPolynomial S (verticalCoefficients zetaSquareCoefficient (1/2)) t := by
    unfold subsetPolynomial exponentialSum
    apply Finset.sum_congr rfl
    intro n hn
    have h := LSeries_term_vertical zetaSquareCoefficient (1/2) t (hS n hn)
    simpa only [ofReal_div,ofReal_one,ofReal_ofNat] using h
  rw [hpoly,add_sub_cancel_left]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [xiFiniteKernel,finiteMellin_original_polynomial S hS]
  norm_num

end Legendre.Zeta
