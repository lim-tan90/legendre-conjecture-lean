/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.FourthMomentCutoffs
public import Legendre.Layer4.FourthMoment.XiCriticalReflection
public import Legendre.Layer4.FourthMoment.XiShortPolynomial
public import Legendre.Layer4.MomentDyadic

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Filter Density Density.Moment
open scoped Topology ComplexConjugate

theorem xiCriticalEnergy_Icc (M : ℕ) :
    xiCriticalEnergy (Finset.Icc 1 M) = harmonicDivisorSquare (M : ℝ) := by
  unfold xiCriticalEnergy coefficientEnergy harmonicDivisorSquare
  rw [Nat.floor_natCast]
  apply Finset.sum_congr rfl
  intro n hn
  rw [verticalCoefficients_square_div _ _ n (Finset.mem_Icc.mp hn).1,
    show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one,zetaSquareCoefficient,Complex.norm_natCast]

theorem xiCriticalEnergy_Ioc {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    xiCriticalEnergy (Finset.Ioc M N) =
      xiCriticalEnergy (Finset.Icc 1 N)-xiCriticalEnergy (Finset.Icc 1 M) := by
  classical
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
    apply Finset.disjoint_left.2
    intro n hn hm
    exact (not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hm).1
  have hsets : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
    symm
    rw [← Finset.coe_inj,Finset.coe_union,Finset.coe_Icc,Finset.coe_Ioc,Finset.coe_Icc,
      Set.Icc_union_Ioc_eq_Icc hM hMN]
  nth_rewrite 1 [hsets]
  unfold xiCriticalEnergy coefficientEnergy
  rw [Finset.sum_union hdisj,add_sub_cancel_left]

private theorem tendsto_xiCriticalEnergy_cutoff {N : ℝ → ℕ}
    (hN : Tendsto N atTop atTop)
    (hlog : Tendsto (fun T : ℝ => Real.log (N T)/Real.log T) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => xiCriticalEnergy (Finset.Icc 1 (N T))/(Real.log T)^4)
      atTop (𝓝 (1/(4*Real.pi^2))) := by
  have hA := harmonicDivisorSquare_tendsto_log_four.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp hN)
  have hl := hA.mul (hlog.pow 4)
  simp only [one_pow,mul_one] at hl
  apply hl.congr'
  filter_upwards [hN.eventually_ge_atTop 2] with T hT
  have hNpos : (1 : ℝ) < N T := by exact_mod_cast (show 1 < N T by omega)
  have hl₀ := (Real.log_pos hNpos).ne'
  simp only [xiCriticalEnergy_Icc,Function.comp_apply,div_pow]
  field_simp [hl₀]

theorem tendsto_xiCriticalEnergy_short :
    Tendsto (fun T : ℝ => xiCriticalEnergy (Finset.Icc 1 (fourthMomentShortCutoff T))/(Real.log T)^4)
      atTop (𝓝 (1/(4*Real.pi^2))) :=
  tendsto_xiCriticalEnergy_cutoff fourthMomentShortCutoff_tendsto fourthMomentShortCutoff_log_ratio

theorem tendsto_xiCriticalEnergy_contour :
    Tendsto (fun T : ℝ => xiCriticalEnergy (Finset.Icc 1 (fourthMomentContourCutoff T))/(Real.log T)^4)
      atTop (𝓝 (1/(4*Real.pi^2))) :=
  tendsto_xiCriticalEnergy_cutoff fourthMomentContourCutoff_tendsto fourthMomentContourCutoff_log_ratio

private theorem tendsto_xiCriticalEnergy_middle :
    Tendsto (fun T : ℝ =>
      xiCriticalEnergy (Finset.Ioc (fourthMomentShortCutoff T) (fourthMomentContourCutoff T))/(Real.log T)^4)
      atTop (𝓝 0) := by
  have h := tendsto_xiCriticalEnergy_contour.sub tendsto_xiCriticalEnergy_short
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [fourthMomentCutoffs_eventually] with T hT
  obtain ⟨hT,hM,hMT,hlog,hNlo,hNhi,hfreq⟩ := hT
  have hMN : fourthMomentShortCutoff T ≤ fourthMomentContourCutoff T := by
    exact_mod_cast (show (fourthMomentShortCutoff T : ℝ) ≤ fourthMomentContourCutoff T by linarith only [hMT,hT,hNlo])
  rw [xiCriticalEnergy_Ioc hM hMN,sub_div]

private theorem tendsto_xiContour_cubic_log :
    Tendsto (fun T : ℝ => (1+Real.log (fourthMomentContourCutoff T))^3/(Real.log T)^4)
      atTop (𝓝 0) := by
  have hInv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hAdd := hInv.add fourthMomentContourCutoff_log_ratio
  rw [zero_add] at hAdd
  have h := (hAdd.pow 3).mul hInv
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hp := (Real.log_pos hT).ne'
  field_simp [hp]

/-- Dividing the short-polynomial mean-square error by its fourth-moment
scale gives a quantity tending to zero on positive height shells. -/
theorem tendsto_xiSmoothedZetaSquare_short_error :
    Tendsto (fun T : ℝ => (∫ t in Icc (T/2) T,
      ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-
        xiCriticalPolynomial (fourthMomentShortCutoff T) t‖^2)/(T*(Real.log T)^4))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hMean⟩ := xiSmoothedZetaSquare_short_polynomial_mean
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp fourthMomentShortCutoff_relative
  simp only [Real.sqrt_zero] at hSqrt
  have hHead := hSqrt.mul tendsto_xiCriticalEnergy_short
  rw [zero_mul] at hHead
  have h := ((hHead.add tendsto_xiCriticalEnergy_middle).add tendsto_xiContour_cubic_log).const_mul C
  simp only [add_zero,mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · filter_upwards [fourthMomentCutoffs_eventually] with T hT
    obtain ⟨hT,hM,hMT,hlog,hNlo,hNhi,hfreq⟩ := hT
    have hT₀ : 0 < T := by linarith only [hT]
    have hl : 0 < Real.log T := Real.log_pos (by linarith only [hT])
    have hh := (hMean (fourthMomentShortCutoff T) (fourthMomentContourCutoff T) T
      (by linarith only [hT]) hM hMT hlog hNlo hNhi).2
    apply (div_le_div_of_nonneg_right hh (by positivity)).trans_eq
    dsimp only [Function.comp_apply]
    field_simp [hT₀.ne',hl.ne']

/-- The short polynomial and its actual reflected partner. -/
noncomputable def xiReflectedPolynomial (M : ℕ) (t : ℝ) : ℂ :=
  xiCriticalPolynomial M t+conj (xiCriticalPhase t)*conj (xiCriticalPolynomial M t)

/-- Multiplication by the unit reflection phase costs at most a factor of four in energy. -/
theorem norm_riemannZeta_critical_sq_sub_reflected_le (M : ℕ) (t : ℝ) :
    ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)^2-xiReflectedPolynomial M t‖^2 ≤
      4*‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-xiCriticalPolynomial M t‖^2 := by
  let s := (1/2 : ℂ)+(t : ℂ)*I
  let a := xiSmoothedZetaSquare s-xiCriticalPolynomial M t
  change ‖riemannZeta s^2-xiReflectedPolynomial M t‖^2 ≤ 4*‖a‖^2
  have h : riemannZeta s^2-xiReflectedPolynomial M t =
      a+conj (xiCriticalPhase t)*conj a := by
    have hh := riemannZeta_critical_square_eq_smoothed_reflection t
    change riemannZeta s^2 = _ at hh
    rw [hh,xiReflectedPolynomial]
    simp only [a,map_sub]
    ring
  rw [h]
  have he := norm_add_le a (conj (xiCriticalPhase t)*conj a)
  rw [norm_mul,norm_conj,norm_conj,norm_xiCriticalPhase,one_mul] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)

/-- The reflected short polynomial approximates the actual zeta square
in normalized mean square. -/
theorem tendsto_riemannZeta_square_short_error :
    Tendsto (fun T : ℝ => (∫ t in Icc (T/2) T,
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)^2-
        xiReflectedPolynomial (fourthMomentShortCutoff T) t‖^2)/(T*(Real.log T)^4))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hMean⟩ := xiSmoothedZetaSquare_short_polynomial_mean
  have hz := tendsto_xiSmoothedZetaSquare_short_error.const_mul 4
  rw [mul_zero] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · filter_upwards [fourthMomentCutoffs_eventually] with T hT
    obtain ⟨hT,hM,hMT,hlog,hNlo,hNhi,hfreq⟩ := hT
    let M := fourthMomentShortCutoff T
    have hT₁ : 1 ≤ T := by linarith only [hT]
    have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
    have he := (hMean M (fourthMomentContourCutoff T) T hT₁ hM hMT hlog hNlo hNhi).1
    have hPhase := continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
    have hP : Continuous (xiCriticalPolynomial M) := subsetPolynomial_continuous _ _
    have hR : Continuous (xiReflectedPolynomial M) := hP.add (hPhase.star.mul hP.star)
    have hf : IntegrableOn (fun t : ℝ =>
        ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)^2-xiReflectedPolynomial M t‖^2) (Icc (T/2) T) :=
      ((zeta_critical_continuous.pow 2).sub hR |>.norm.pow 2).continuousOn.integrableOn_Icc
    have hh := integral_mono hf (he.const_mul 4) (norm_riemannZeta_critical_sq_sub_reflected_le M)
    rw [integral_const_mul] at hh
    apply (div_le_div_of_nonneg_right hh (by positivity)).trans_eq
    ring

end Legendre.Zeta
