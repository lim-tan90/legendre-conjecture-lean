/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiFiniteLeftExpansion
public import Legendre.Layer4.XiFiniteContinuity
public import Legendre.Layer4.DivisorEnergy

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

private theorem xiMellinKernel_left_shell :
    ∃ C : ℝ, 0 < C ∧ ∀ (T t u : ℝ), 1 ≤ T → T/2 ≤ t →
      ‖xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) (((-(1/4) : ℝ) : ℂ)+u*I)‖ ≤
        C*T^(-(1/4 : ℝ))*momentGaussian u := by
  let K := (Real.pi*xiMellinConstant)/(1/4)
  have hK : 0 < K := div_pos (mul_pos Real.pi_pos xiMellinConstant_pos) (by norm_num)
  refine ⟨4*K,by positivity,?_⟩
  intro T t u hT ht
  let s := (1/2 : ℂ)+(t : ℂ)*I
  have hs : s.re = 1/2 := by simp [s]
  have ht₀ : 0 < t := by linarith only [hT,ht]
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hsi : s.im = t := by norm_num [s]
  have hX : T/4 ≤ |s.im|/2+2 := by
    rw [hsi,abs_of_pos ht₀]
    linarith only [ht]
  have hpow : (|s.im|/2+2)^(-(1/4 : ℝ)) ≤ 4*T^(-(1/4 : ℝ)) := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < T/4) hX (by norm_num)).trans
    rw [Real.div_rpow hT₀.le (by norm_num : (0 : ℝ) ≤ 4),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      div_inv_eq_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT₀.le _)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (by norm_num : (1/4 : ℝ) ≤ 1)
  have hh := xiMellinKernel_signed_line hs (-(1/4)) u le_rfl (by norm_num) (by norm_num)
  have hb : ‖xiMellinKernel s (((-(1/4) : ℝ) : ℂ)+u*I)‖ ≤
      K*(|s.im|/2+2)^(-(1/4 : ℝ))*momentGaussian u := by
    simpa only [K,abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)] using hh
  change ‖xiMellinKernel s (((-(1/4) : ℝ) : ℂ)+u*I)‖ ≤ (4*K)*T^(-(1/4 : ℝ))*momentGaussian u
  calc
    _ ≤ K*(|s.im|/2+2)^(-(1/4 : ℝ))*momentGaussian u := hb
    _ ≤ K*(4*T^(-(1/4 : ℝ)))*momentGaussian u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (momentGaussian_pos u).le
    _ = _ := by ring

/-- Quarter-line coefficient energy is at most the critical energy times the
square root of the cutoff. -/
theorem critical_vertical_energy_left_le (M : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 M) :
    coefficientEnergy S (verticalCoefficients zetaSquareCoefficient (1/4)) ≤
      √(M : ℝ)*coefficientEnergy S (verticalCoefficients zetaSquareCoefficient (1/2)) := by
  rw [coefficientEnergy,coefficientEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn₀ : 0 < n := (Finset.mem_Icc.mp (hS hn)).1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hnM : (n : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).2
  rw [verticalCoefficients_square_div _ _ n hn₀,verticalCoefficients_square_div _ _ n hn₀,
    show (2 : ℝ)*(1/4) = 1/2 by norm_num,show (2 : ℝ)*(1/2) = 1 by norm_num,
    Real.rpow_one,← Real.sqrt_eq_rpow]
  calc
    _ = √(n : ℝ)*(‖zetaSquareCoefficient n‖^2/(n : ℝ)) := by
      apply (div_eq_iff (Real.sqrt_pos.2 hnR).ne').2
      rw [mul_comm,← mul_assoc,Real.mul_self_sqrt hnR.le,mul_comm,div_mul_cancel₀ _ hnR.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnM) (by positivity)

/-- The quarter-line energy with its height factor is bounded by the
critical-line energy times the square root of the cutoff-to-height ratio. -/
theorem scaled_critical_vertical_energy_left_le (M : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 M) (T : ℝ) (hT : 0 < T) :
    T^(-(1/2 : ℝ))*coefficientEnergy S (verticalCoefficients zetaSquareCoefficient (1/4)) ≤
      √((M : ℝ)/T)*coefficientEnergy S (verticalCoefficients zetaSquareCoefficient (1/2)) := by
  have hroot : T^(-(1/2 : ℝ))*√(M : ℝ) = √((M : ℝ)/T) := by
    rw [Real.rpow_neg hT.le,← Real.sqrt_eq_rpow,Real.sqrt_div (Nat.cast_nonneg M),div_eq_mul_inv,mul_comm]
  calc
    _ ≤ T^(-(1/2 : ℝ))*(√(M : ℝ)*coefficientEnergy S
        (verticalCoefficients zetaSquareCoefficient (1/2))) :=
      mul_le_mul_of_nonneg_left (critical_vertical_energy_left_le M S hS) (by positivity)
    _ = _ := by rw [← mul_assoc,hroot]

/-- On a height shell the normalized contour terms are approximated in
mean square by their critical Dirichlet polynomial. The error uses the
quarter-line coefficient energy and a factor of the inverse square root of height. -/
theorem xiFiniteSquare_left_error_quarter_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ T → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      (∫ t in Icc (T/2) T, ‖(∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n) -
        subsetPolynomial S (verticalCoefficients zetaSquareCoefficient (1/2)) t‖^2) ≤
          C*((M : ℝ)+T)*T^(-(1/2 : ℝ))*coefficientEnergy S
            (verticalCoefficients zetaSquareCoefficient (1/4)) := by
  obtain ⟨K,hK,hbound⟩ := xiMellinKernel_left_shell
  let G := ∫ u : ℝ, momentGaussian u
  have hG : 0 < G := momentGaussian_integral_pos
  refine ⟨K^2*G^2*(2+2*Real.pi), by positivity,?_⟩
  intro M T hT S hS
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let Iₜ := Icc (T/2) T
  let a := verticalCoefficients zetaSquareCoefficient (1/4)
  let b := verticalCoefficients zetaSquareCoefficient (1/2)
  let C := K*T^(-(1/4 : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let p := fun t : ℝ => ∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let q := subsetPolynomial S b
  let W := fun t => ∫ u : ℝ, momentGaussian u*‖subsetPolynomial S a (t+u)‖^2
  have hpos : ∀ n ∈ S, 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp (hS hn)).1
  have hsub : Iₜ ⊆ Icc (-T) T := fun t ht => ⟨by linarith only [ht.1,hT],ht.2⟩
  have hW : IntegrableOn W (Icc (-T) T) := (gaussian_subset_integrable S a T).integral_prod_left
  have hP : ContinuousOn p (Icc (-T) T) := xiFiniteSquare_continuousOn S hpos T hT
  have hQ : Continuous q := subsetPolynomial_continuous S b
  have hpoint (t : ℝ) (ht : t ∈ Iₜ) : ‖p t-q t‖^2 ≤ C^2*G*W t := by
    let s := (1/2 : ℂ)+(t : ℂ)*I
    let f := fun u : ℝ => xiMellinKernel s (((-(1/4) : ℝ) : ℂ)+u*I)*
      subsetPolynomial S a (t+u)
    change ‖(∑ n ∈ S, xiSquareIntegralTerm s n)-
      subsetPolynomial S (verticalCoefficients zetaSquareCoefficient (1/2)) t‖^2 ≤ _
    rw [xiSquareIntegralTerm_sum_sub_critical_polynomial t S hpos,norm_mul]
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le_one) 2).trans
    apply gaussian_integral_cauchy f (fun u => ‖subsetPolynomial S a (t+u)‖) C (∑ n ∈ S, ‖a n‖)
    · exact ((subsetPolynomial_continuous S a).comp (continuous_const.add continuous_id)).norm
    · intro u; exact norm_nonneg _
    · intro u; exact subsetPolynomial_norm S a (t+u)
    · intro u
      dsimp only [f,s]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound T t u hT ht.1) (norm_nonneg _)
  have hp : (∫ t in Iₜ, ‖p t-q t‖^2) ≤ C^2*G*(∫ t in Iₜ, W t) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (((hP.sub hQ.continuousOn).norm.pow 2).integrableOn_Icc.mono_set hsub)
      ((hW.mono_set hsub).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpoint t ht
  have hWmean : (∫ t in Iₜ, W t) ≤ G*(2*T+2*Real.pi*(M : ℝ))*coefficientEnergy S a := by
    apply (setIntegral_mono_set hW (Filter.Eventually.of_forall fun t =>
      integral_nonneg fun u => mul_nonneg (momentGaussian_pos u).le (sq_nonneg _))
      (Filter.Eventually.of_forall hsub)).trans
    exact gaussian_subset_mean S a M hS T hT₀.le
  have hlen : 2*T+2*Real.pi*(M : ℝ) ≤ (2+2*Real.pi)*((M : ℝ)+T) := by
    nlinarith [Real.pi_pos,show (0 : ℝ) ≤ M by positivity]
  have hscale : C^2 = K^2*T^(-(1/2 : ℝ)) := by
    dsimp only [C]
    rw [mul_pow,← Real.rpow_mul_natCast hT₀.le]
    norm_num
  apply hp.trans
  calc
    _ ≤ C^2*G*(G*(2*T+2*Real.pi*(M : ℝ))*coefficientEnergy S a) :=
      mul_le_mul_of_nonneg_left hWmean (by positivity)
    _ ≤ C^2*G*(G*((2+2*Real.pi)*((M : ℝ)+T))*(coefficientEnergy S a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hG.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [hscale]; ring

/-- On a height shell the normalized contour terms are approximated in
mean square by their critical Dirichlet polynomial. The loss is proportional
to the square root of the ratio of the polynomial length to the height. -/
theorem xiFiniteSquare_left_error_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ T → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      (∫ t in Icc (T/2) T, ‖(∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n) -
        subsetPolynomial S (verticalCoefficients zetaSquareCoefficient (1/2)) t‖^2) ≤
          C*((M : ℝ)+T)*(√((M : ℝ)/T))*coefficientEnergy S
            (verticalCoefficients zetaSquareCoefficient (1/2)) := by
  obtain ⟨C,hC,h⟩ := xiFiniteSquare_left_error_quarter_mean
  refine ⟨C,hC,?_⟩
  intro M T hT S hS
  have hTp := zero_lt_one.trans_le hT
  refine (h M T hT S hS).trans ?_
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (scaled_critical_vertical_energy_left_le M S hS T hTp)
      (show 0 ≤ C*((M : ℝ)+T) by positivity)

end Legendre.Zeta
