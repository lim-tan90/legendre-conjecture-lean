/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalInterference
public import Legendre.Layer4.FourthMoment.XiFourthMomentApproximationLimit
public import Legendre.Layer4.FourthMoment.MeanSquareComparison

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Filter Density Density.Moment
open scoped Topology ComplexConjugate

theorem continuous_xiReflectedPolynomial (M : ℕ) : Continuous (xiReflectedPolynomial M) := by
  have hP : Continuous (xiCriticalPolynomial M) := subsetPolynomial_continuous _ _
  have hPhase := continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
  exact hP.add (hPhase.star.mul hP.star)

private theorem tendsto_critical_energy_scaled_cutoff :
    Tendsto (fun T : ℝ => (fourthMomentShortCutoff T : ℝ)/T*
      (xiCriticalEnergy (Finset.Icc 1 (fourthMomentShortCutoff T))/(Real.log T)^4)) atTop (𝓝 0) := by
  simpa only [zero_mul] using fourthMomentShortCutoff_relative.mul tendsto_xiCriticalEnergy_short

theorem tendsto_xiCriticalPolynomial_shell_mean :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T/2..T,
      ‖xiCriticalPolynomial (fourthMomentShortCutoff T) t‖^2)/(T*(Real.log T)^4))
      atTop (𝓝 (1/(8*Real.pi^2))) := by
  let E := fun T => xiCriticalEnergy (Finset.Icc 1 (fourthMomentShortCutoff T))/(Real.log T)^4
  let Q := fun T : ℝ => (∫ t : ℝ in T/2..T,
    ‖xiCriticalPolynomial (fourthMomentShortCutoff T) t‖^2)/(T*(Real.log T)^4)
  have hE : Tendsto (fun T => E T/2) atTop (𝓝 (1/(8*Real.pi^2))) := by
    have h := tendsto_xiCriticalEnergy_short.div_const 2
    rw [show (1/(4*Real.pi^2))/2 = (1/(8*Real.pi^2)) by ring] at h
    exact h
  have hDiff : Tendsto (fun T => Q T-E T/2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz := tendsto_critical_energy_scaled_cutoff.const_mul (2*Real.pi)
    rw [mul_zero] at hz
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    let M := fourthMomentShortCutoff T
    let b := verticalCoefficients zetaSquareCoefficient (1/2)
    let D := xiCriticalEnergy (Finset.Icc 1 M)
    let J := ∫ t : ℝ in T/2..T, ‖xiCriticalPolynomial M t‖^2
    let K := T*(Real.log T)^4
    have hT₀ : 0 < T := by linarith only [hT]
    have hl : 0 < Real.log T := Real.log_pos (by linarith only [hT])
    have hK : 0 < K := mul_pos hT₀ (pow_pos hl _)
    have hm := abs_integral_dirichletPolynomial_sub_diagonal_le_linear M b (T/2) T
    change |J-(T-T/2)*D| ≤ 2*Real.pi*(M : ℝ)*D at hm
    rw [show T-T/2 = T/2 by ring] at hm
    change ‖J/K-(D/(Real.log T)^4)/2‖ ≤ 2*Real.pi*(((M : ℝ)/T)*(D/(Real.log T)^4))
    rw [Real.norm_eq_abs,show J/K-(D/(Real.log T)^4)/2 = (J-(T/2)*D)/K by
      dsimp only [K]; field_simp [hT₀.ne',hl.ne'],abs_div,abs_of_pos hK]
    exact (div_le_div_of_nonneg_right hm hK.le).trans_eq (by dsimp [K]; ring)
  have h := hDiff.add hE
  rw [zero_add] at h
  exact h.congr (fun T => by dsimp only [Q]; ring)

theorem tendsto_xiCriticalPolynomial_cross_mean :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T/2..T, xiCriticalPhase t*
      (xiCriticalPolynomial (fourthMomentShortCutoff T) t)^2).re/(T*(Real.log T)^4))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hz := tendsto_critical_energy_scaled_cutoff.const_mul 2
  rw [mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
  filter_upwards [fourthMomentCutoffs_eventually] with T hT
  obtain ⟨hT,hM,hMT,hlog,hNlo,hNhi,hgap⟩ := hT
  let M := fourthMomentShortCutoff T
  let D := xiCriticalEnergy (Finset.Icc 1 M)
  have hT₀ : 0 < T := by linarith only [hT]
  have hK : 0 < T*(Real.log T)^4 := mul_pos hT₀ (pow_pos (Real.log_pos (by linarith only [hT])) _)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hK]
  apply (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (norm_integral_xiCriticalPhase_mul_polynomial_sq_le M T hT₀ hgap)) hK.le).trans_eq
  change 2*(M : ℝ)*D/(T*(Real.log T)^4) = 2*((M : ℝ)/T*(D/(Real.log T)^4))
  ring

/-- The reflected polynomial has two equal diagonals and an explicit phase integral. -/
theorem xiReflectedPolynomial_mean_split (M : ℕ) {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in Icc A B, ‖xiReflectedPolynomial M t‖^2) =
      2*(∫ t : ℝ in A..B, ‖xiCriticalPolynomial M t‖^2)+
      2*(∫ t : ℝ in A..B, xiCriticalPhase t*(xiCriticalPolynomial M t)^2).re := by
  let P := xiCriticalPolynomial M
  let g := fun t : ℝ => xiCriticalPhase t*(P t)^2
  have hP : Continuous P := subsetPolynomial_continuous _ _
  have hPhase := continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
  have hg : Continuous g := hPhase.mul (hP.pow 2)
  have hPint : IntegrableOn (fun t => ‖P t‖^2) (Icc A B) := (hP.norm.pow 2).continuousOn.integrableOn_Icc
  have hgint : IntegrableOn g (Icc A B) := hg.continuousOn.integrableOn_Icc
  have hRe : IntegrableOn (fun t => (g t).re) (Icc A B) :=
    (continuous_re.comp hg).continuousOn.integrableOn_Icc
  have he (t : ℝ) : ‖xiReflectedPolynomial M t‖^2 = 2*‖P t‖^2+2*(g t).re :=
    norm_square_add_phase_conj (P t) (xiCriticalPhase t) (norm_xiCriticalPhase t)
  simp_rw [he]
  have hre : (∫ t in Icc A B, (g t).re) = (∫ t in Icc A B, g t).re := integral_re hgint
  have hp2 : Integrable (fun t => 2*‖P t‖^2) (volume.restrict (Icc A B)) := hPint.const_mul 2
  have hr2 : Integrable (fun t => 2*(g t).re) (volume.restrict (Icc A B)) := hRe.const_mul 2
  rw [integral_add hp2 hr2,integral_const_mul,integral_const_mul,hre]
  simp only [intervalIntegral.integral_of_le hAB,integral_Icc_eq_integral_Ioc,P,g]

theorem tendsto_xiReflectedPolynomial_shell_mean :
    Tendsto (fun T : ℝ => (∫ t in Icc (T/2) T,
      ‖xiReflectedPolynomial (fourthMomentShortCutoff T) t‖^2)/(T*(Real.log T)^4))
      atTop (𝓝 (1/(4*Real.pi^2))) := by
  have h := (tendsto_xiCriticalPolynomial_shell_mean.const_mul 2).add
    (tendsto_xiCriticalPolynomial_cross_mean.const_mul 2)
  rw [mul_zero,add_zero,show 2*(1/(8*Real.pi^2)) = (1/(4*Real.pi^2)) by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  rw [xiReflectedPolynomial_mean_split (fourthMomentShortCutoff T) (by linarith only [hT]),
    add_div]
  ring

/-- The actual critical-line zeta fourth moment has Ingham's coefficient
on positive dyadic shells, with the normalization by the upper height. -/
theorem zeta_fourth_moment_shell_tendsto :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T/2..T,
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/(T*(Real.log T)^4))
      atTop (𝓝 (1/(4*Real.pi^2))) := by
  let f : ℝ → ℂ := fun t => riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)^2
  let F := fun T : ℝ => (∫ t in Icc (T/2) T, ‖f t‖^2)/(T*(Real.log T)^4)
  let G := fun T : ℝ => (∫ t in Icc (T/2) T,
    ‖xiReflectedPolynomial (fourthMomentShortCutoff T) t‖^2)/(T*(Real.log T)^4)
  let E := fun T : ℝ => (∫ t in Icc (T/2) T,
    ‖f t-xiReflectedPolynomial (fourthMomentShortCutoff T) t‖^2)/(T*(Real.log T)^4)
  have hE : Tendsto E atTop (𝓝 0) := tendsto_riemannZeta_square_short_error
  have hG : Tendsto G atTop (𝓝 (1/(4*Real.pi^2))) := tendsto_xiReflectedPolynomial_shell_mean
  have hF : Tendsto (fun T => F T-G T) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hSE := Real.continuous_sqrt.continuousAt.tendsto.comp hE
    have hSG := Real.continuous_sqrt.continuousAt.tendsto.comp hG
    have h := (((hSE.mul hSG).const_mul 2).add hE)
    simp only [Real.sqrt_zero,zero_mul,mul_zero,add_zero] at h
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    have hK : 0 < T*(Real.log T)^4 := mul_pos (by linarith only [hT])
      (pow_pos (Real.log_pos (by linarith only [hT])) _)
    rw [Real.norm_eq_abs]
    have hf : Continuous f := zeta_critical_continuous.pow 2
    simpa only [Function.comp_apply,mul_assoc] using
      abs_div_integral_norm_sq_sub_le_of_mean (A := T/2) (B := T) hK
        hf (continuous_xiReflectedPolynomial (fourthMomentShortCutoff T))
  have h := hF.add hG
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have h : T/2 ≤ T := by linarith only [hT]
  rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  simp only [F,f,norm_pow,← pow_mul,show (2 : ℕ)*2 = 4 by decide]
  ring

end Legendre.Zeta
