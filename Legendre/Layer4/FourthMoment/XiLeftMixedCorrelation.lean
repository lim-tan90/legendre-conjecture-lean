/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalCoefficientEstimates
public import Legendre.Layer4.FourthMoment.XiMellinMixedMean

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- The correlation between the short critical divisor polynomial and
its left-line contour remainder costs only three logarithms. -/
theorem norm_integral_xiLeftRemainder_mul_conj_critical_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      ‖∫ t : ℝ in T/2..T,
        ((∑ n ∈ Finset.Icc 1 M, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)-
          xiCriticalPolynomial M t)*star (xiCriticalPolynomial M t)‖ ≤
        C*T*(1+Real.log T)^3 := by
  obtain ⟨B,hB,hCorr⟩ := norm_integral_xiMellinKernel_contour_mix_dirichlet_le
  let C := 4*B*(8*(Real.pi+4)+2)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro M T hT hM hMT
  let a := verticalCoefficients zetaSquareCoefficient (1/4)
  let b := verticalCoefficients zetaSquareCoefficient (1/2)
  let S := Finset.Icc 1 M
  let L := 1+Real.log M
  let L₀ := 1+Real.log T
  let Q := (M : ℝ)^(1/4 : ℝ)
  let r := (M : ℝ)^(-(1/8 : ℝ))
  have h₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : 0 < (M : ℝ) := zero_lt_one.trans_le h₁
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hQ : 0 < Q := Real.rpow_pos_of_pos hMp _
  have hr : 0 < r := Real.rpow_pos_of_pos hMp _
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg h₁]
  have hLcomp : L^3 ≤ L₀^3 :=
    pow_le_pow_left₀ hL (add_le_add_right (Real.log_le_log hMp hMT) 1) _
  have hR : r^2 = (M : ℝ)^(-(1/4 : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul hMp.le]
    norm_num
  have hRinv : (r⁻¹)^2 = Q := by
    rw [inv_pow,hR,Real.rpow_neg hMp.le,inv_inv]
  have hRmul : r^2*(M : ℝ)^(1/2 : ℝ) = Q := by
    rw [hR,← Real.rpow_add hMp,show -(1/4 : ℝ)+1/2 = 1/4 by norm_num]
  have hBudget :
      r^2*dirichletIndexEnergy M a+(r⁻¹)^2*dirichletIndexEnergy M b ≤
        2*Q*((Real.pi+4)*(M : ℝ)*L^3) := by
    have hQb : r^2*dirichletIndexEnergy M a ≤ Q*dirichletIndexEnergy M b := by
      apply (mul_le_mul_of_nonneg_left (xiQuarterIndexEnergy_le M) (sq_nonneg r)).trans_eq
      rw [← mul_assoc,hRmul]
    rw [hRinv]
    calc
      _ ≤ Q*dirichletIndexEnergy M b+Q*dirichletIndexEnergy M b := add_le_add_left hQb _
      _ = (2*Q)*dirichletIndexEnergy M b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (xiCriticalIndexEnergy_le M hM) (by positivity)
  have hDiag : (T/2)*(∑ n ∈ S, ‖a n‖*‖b n‖) ≤ 2*Q*(T*L^3) := by
    have h := mul_le_mul_of_nonneg_left (xiQuarterCritical_abs_pairing_le M hM)
      (show 0 ≤ T/2 by positivity)
    exact h.trans_eq (by ring)
  have hBracket :
      4*(r^2*dirichletIndexEnergy M a+(r⁻¹)^2*dirichletIndexEnergy M b)+
        (T/2)*(∑ n ∈ S, ‖a n‖*‖b n‖) ≤ Q*((8*(Real.pi+4)+2)*T*L^3) := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMT
      (show 0 ≤ Real.pi+4 by positivity)) (pow_nonneg hL 3)
    calc
      _ ≤ 4*(2*Q*((Real.pi+4)*(M : ℝ)*L^3))+2*Q*(T*L^3) :=
        add_le_add (mul_le_mul_of_nonneg_left hBudget (by norm_num)) hDiag
      _ ≤ 4*(2*Q*((Real.pi+4)*T*L^3))+2*Q*(T*L^3) :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*Q)) (by norm_num)) _
      _ = _ := by ring
  have hHQ : T^(-(1/4 : ℝ))*Q ≤ 1 := by
    rw [Real.rpow_neg hTp.le,← div_eq_inv_mul,div_le_one (Real.rpow_pos_of_pos hTp _)]
    exact Real.rpow_le_rpow hMp.le hMT (by norm_num)
  let w := fun u : ℝ => (((-(1/4) : ℝ) : ℂ)+(u : ℂ)*I)
  let k := fun t u : ℝ => xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) (w u)
  let J := ∫ t : ℝ in T/2..T,
    (∫ u : ℝ, k t u*dirichletPolynomial M a (t+u))*star (dirichletPolynomial M b t)
  have hbnd : ‖J‖ ≤ C*T*L₀^3 := by
    have h := hCorr T (-(1/4)) hT le_rfl (by norm_num) (by norm_num) M a b r hr
    rw [abs_of_neg (by norm_num : -(1/4 : ℝ) < 0),neg_neg,div_eq_mul_inv B,
      show (1/4 : ℝ)⁻¹ = 4 by norm_num] at h
    change ‖J‖ ≤ (B*4)*T^(-(1/4 : ℝ))*_ at h
    calc
      _ ≤ (B*4)*T^(-(1/4 : ℝ))*(Q*((8*(Real.pi+4)+2)*T*L^3)) :=
        h.trans (mul_le_mul_of_nonneg_left hBracket (by positivity))
      _ = (T^(-(1/4 : ℝ))*Q)*(C*T*L^3) := by dsimp only [C]; ring
      _ ≤ 1*(C*T*L₀^3) :=
        mul_le_mul hHQ (mul_le_mul_of_nonneg_left hLcomp (by dsimp [C]; positivity))
          (by dsimp [C]; positivity) zero_le_one
      _ = _ := one_mul _
  have hResidue (t : ℝ) : (∑ n ∈ Finset.Icc 1 M, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)-
      xiCriticalPolynomial M t = (2*(Real.pi : ℂ))⁻¹*
        ∫ u : ℝ, k t u*dirichletPolynomial M a (t+u) :=
    xiSquareIntegralTerm_sum_sub_critical_polynomial t S (fun _ hn => (Finset.mem_Icc.mp hn).1)
  simp_rw [hResidue,mul_assoc,intervalIntegral.integral_const_mul]
  change ‖(2*(Real.pi : ℂ))⁻¹*J‖ ≤ C*(T*L₀^3)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le_one).trans (hbnd.trans_eq (by ring))

/-- The squared norm of the finite contour head agrees with the critical
divisor-polynomial mean up to a uniform cubic-logarithmic error. -/
theorem abs_integral_xiFiniteHead_mean_sub_critical_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      |(∫ t : ℝ in T/2..T,
          ‖∑ n ∈ Finset.Icc 1 M, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n‖^2)-
        (∫ t : ℝ in T/2..T, ‖xiCriticalPolynomial M t‖^2)| ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨B,hB,hCross⟩ := norm_integral_xiLeftRemainder_mul_conj_critical_le
  obtain ⟨D,hD,hLeft⟩ := xiFiniteSquare_left_error_quarter_mean
  let C := 2*B+4*D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro M T hT hM hMT
  let S := Finset.Icc 1 M
  let I₀ := Icc (T/2) T
  let P := xiCriticalPolynomial M
  let H := fun t : ℝ => ∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let R := fun t : ℝ => H t-P t
  let X := fun t : ℝ => R t*star (P t)
  let L := 1+Real.log T
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hAB : T/2 ≤ T := by linarith only [hTp]
  have hsub : I₀ ⊆ Icc (-T) T := fun t ht => ⟨by linarith only [ht.1,hTp],ht.2⟩
  have hp : Continuous P := subsetPolynomial_continuous _ _
  have hh : ContinuousOn H I₀ :=
    (xiFiniteSquare_continuousOn S (fun _ hn => (Finset.mem_Icc.mp hn).1) T hT).mono hsub
  have hr : ContinuousOn R I₀ := hh.sub hp.continuousOn
  have hx : ContinuousOn X I₀ := hr.mul hp.star.continuousOn
  have hpI : IntegrableOn (fun t => ‖P t‖^2) I₀ := (hp.norm.pow 2).continuousOn.integrableOn_Icc
  have hrI : IntegrableOn (fun t => ‖R t‖^2) I₀ := (hr.norm.pow 2).integrableOn_Icc
  have hxI : IntegrableOn X I₀ := hx.integrableOn_Icc
  have hxre : IntegrableOn (fun t => (X t).re) I₀ :=
    (continuous_re.comp_continuousOn hx).integrableOn_Icc
  have hExpand (t : ℝ) : ‖H t‖^2 = ‖P t‖^2+‖R t‖^2+2*(X t).re := by
    have he : H t = P t+R t := by dsimp only [R]; ring
    rw [he,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
      Complex.normSq_apply,Complex.normSq_apply]
    simp only [X,star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,add_re,add_im]
    ring
  have hEq :
      (∫ t in I₀, ‖H t‖^2)-(∫ t in I₀, ‖P t‖^2) =
        (∫ t in I₀, ‖R t‖^2)+2*(∫ t in I₀, X t).re := by
    simp_rw [hExpand]
    have hpr : IntegrableOn (fun t => ‖P t‖^2+‖R t‖^2) I₀ := hpI.add hrI
    have h2 : IntegrableOn (fun t => 2*(X t).re) I₀ := hxre.const_mul 2
    have hre : (∫ t in I₀, (X t).re) = (∫ t in I₀, X t).re := integral_re hxI
    rw [integral_add hpr h2,integral_add hpI hrI,integral_const_mul,hre]
    ring
  have hCross' : |(∫ t in I₀, X t).re| ≤ B*T*L^3 := by
    have hc := hCross M T hT hM hMT
    rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] at hc
    exact (Complex.abs_re_le_norm _).trans hc
  have hLₘ : 0 ≤ 1+Real.log (M : ℝ) := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [Real.log_nonneg hm]
  have hlog : (1+Real.log (M : ℝ))^3 ≤ L^3 :=
    pow_le_pow_left₀ hLₘ (add_le_add_right
      (Real.log_le_log (by exact_mod_cast (Nat.zero_lt_one.trans_le hM)) hMT) 1) _
  have hsqrt : T^(-(1/2 : ℝ))*√(M : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hTp.le,← Real.sqrt_eq_rpow,← div_eq_inv_mul,div_le_one (Real.sqrt_pos.2 hTp)]
    exact Real.sqrt_le_sqrt hMT
  have hRnorm : (∫ t in I₀, ‖R t‖^2) ≤ 4*D*T*L^3 := by
    have h := hLeft M T hT S Subset.rfl
    have hE := xiQuarterEnergy_le M hM
    have hQ : T^(-(1/2 : ℝ))*coefficientEnergy S (verticalCoefficients zetaSquareCoefficient (1/4)) ≤
        2*L^3 := by
      calc
        _ ≤ T^(-(1/2 : ℝ))*(2*√(M : ℝ)*(1+Real.log M)^3) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
        _ = 2*((T^(-(1/2 : ℝ))*√(M : ℝ))*(1+Real.log M)^3) := by ring
        _ ≤ 2*(1*L^3) := mul_le_mul_of_nonneg_left
          (mul_le_mul hsqrt hlog (pow_nonneg hLₘ _) zero_le_one) (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ D*((M : ℝ)+T)*T^(-(1/2 : ℝ))*coefficientEnergy S
          (verticalCoefficients zetaSquareCoefficient (1/4)) := h
      _ ≤ (D*((M : ℝ)+T))*(2*L^3) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ (D*(2*T))*(2*L^3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hMT]) hD.le)
          (mul_nonneg (by norm_num) (pow_nonneg (by dsimp [L]; linarith only [Real.log_nonneg hT]) _))
      _ = _ := by ring
  simp only [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc]
  change |(∫ t in I₀, ‖H t‖^2)-(∫ t in I₀, ‖P t‖^2)| ≤ C*T*L^3
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤2)]
  exact (add_le_add hRnorm (mul_le_mul_of_nonneg_left hCross' (by norm_num))).trans_eq (by dsimp [C]; ring)

end Legendre.Zeta
