/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiRightMixedCorrelation
public import Legendre.Layer4.FourthMoment.ZetaFourthMomentShellRemainder

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- The unreflected smoothed square contributes half the fourth-moment
main term, with a cubic-log error on each sufficiently high shell. -/
theorem xiSmoothedZetaSquare_shell_remainder :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ in T/2..T, ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)‖^2)-
        T*(Real.log T)^4/(8*Real.pi^2)| ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨a,D,T₀,_,hD,hT₀,hCutoffs⟩ := exists_fourthMoment_fixed_cutoffs
  obtain ⟨A,B,hA,hB,hBounds⟩ := xiSquare_comparable_cutoff_bounds D hD
  obtain ⟨K,hK,hCross⟩ := norm_integral_xiSmoothed_sub_mul_conj_critical_le
  refine ⟨A+2*K+B,T₀,by positivity,hT₀,?_⟩
  intro T hT
  let M := ⌊a*T⌋₊
  let N := fourthMomentContourCutoff T
  let I₀ := Icc (T/2) T
  let P := xiCriticalPolynomial M
  let H := fun t : ℝ => xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)
  let R := fun t : ℝ => H t-P t
  let X := fun t : ℝ => R t*star (P t)
  let L := 1+Real.log T
  let O := T*(Real.log T)^4/(8*Real.pi^2)
  have hT₁ : 1 ≤ T := by linarith only [hT₀,hT]
  have hAB : T/2 ≤ T := by linarith only [hT₁]
  obtain ⟨hM,hMT,hNlog,hNlo,hNhi,hMclose,hNclose,_⟩ := hCutoffs T hT
  obtain ⟨hrI,hR,hP⟩ := hBounds M N T hT₁ hM hMT hNlog hNlo hNhi hMclose hNclose
  have hsub : I₀ ⊆ Icc (-T) T := fun t ht => ⟨by linarith only [ht.1,hT₁],ht.2⟩
  have hp : Continuous P := subsetPolynomial_continuous _ _
  have hh : ContinuousOn H I₀ := (xiSmoothedZetaSquare_continuousOn T hT₁).mono hsub
  have hr : ContinuousOn R I₀ := hh.sub hp.continuousOn
  have hx : ContinuousOn X I₀ := hr.mul hp.star.continuousOn
  have hpI : IntegrableOn (fun t => ‖P t‖^2) I₀ := (hp.norm.pow 2).continuousOn.integrableOn_Icc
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
  have hCross' : |(∫ t in I₀, X t).re| ≤ K*T*L^3 := by
    have hc := hCross M T hT₁ hM hMT
    rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] at hc
    exact (Complex.abs_re_le_norm _).trans hc
  have hHP : |(∫ t in I₀, ‖H t‖^2)-(∫ t in I₀, ‖P t‖^2)| ≤ (A+2*K)*T*L^3 := by
    rw [hEq]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (add_le_add hR (mul_le_mul_of_nonneg_left hCross' (by norm_num))).trans_eq (by ring)
  rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] at hP ⊢
  rw [show (4*Real.pi^2)⁻¹*T*(Real.log T)^4/2 = O by dsimp [O]; ring] at hP
  exact (abs_sub_le _ (∫ t in I₀, ‖P t‖^2) _).trans ((add_le_add hHP hP).trans_eq (by ring))

end Legendre.Zeta
