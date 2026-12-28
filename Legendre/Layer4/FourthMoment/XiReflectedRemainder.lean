/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiSmoothedMeanRemainder

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- Exact reflection identity on a shell, retaining the complex integral
until after integration so cancellation of the real part suffices. -/
theorem zeta_fourth_moment_shell_reflection (T : ℝ) (hT : 1 ≤ T) :
    (∫ t : ℝ in T/2..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4) =
      2*(∫ t : ℝ in T/2..T, ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)‖^2)+
      2*(∫ t : ℝ in T/2..T, xiCriticalPhase t*
        xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)^2).re := by
  let S := Icc (T/2) T
  let F := fun t : ℝ => xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)
  let X := fun t : ℝ => xiCriticalPhase t*(F t)^2
  have hsub : S ⊆ Icc (-T) T := fun t ht => ⟨by linarith only [ht.1,hT],ht.2⟩
  have hf : ContinuousOn F S := (xiSmoothedZetaSquare_continuousOn T hT).mono hsub
  have hPhase := continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
  have hx : ContinuousOn X S := hPhase.continuousOn.mul (hf.pow 2)
  have hX : IntegrableOn X S := hx.integrableOn_Icc
  have hR : IntegrableOn (fun t => (X t).re) S :=
    (continuous_re.comp_continuousOn hx).integrableOn_Icc
  have hF : IntegrableOn (fun t => ‖F t‖^2) S := (hf.norm.pow 2).integrableOn_Icc
  have he (t : ℝ) : ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4 =
      2*‖F t‖^2+2*(X t).re := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,← norm_pow,
      riemannZeta_critical_square_eq_smoothed_reflection]
    exact norm_square_add_phase_conj (F t) (xiCriticalPhase t) (norm_xiCriticalPhase t)
  simp only [intervalIntegral.integral_of_le (by linarith : T/2 ≤ T),← integral_Icc_eq_integral_Ioc,he]
  have hRe : (∫ t in S, (X t).re) = (∫ t in S, X t).re := integral_re hX
  have h₁ : IntegrableOn (fun t => 2*‖F t‖^2) S := hF.const_mul 2
  have h₂ : IntegrableOn (fun t => 2*(X t).re) S := hR.const_mul 2
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,hRe]

/-- Linearize the phase integral about a short polynomial. The discarded
quadratic term costs just the mean square of the approximation error. -/
theorem norm_integral_phase_square_linearization_le {A B : ℝ} (hAB : A ≤ B)
    {F P : ℝ → ℂ} (hf : ContinuousOn F (Icc A B)) (hp : Continuous P) :
    ‖(∫ t : ℝ in A..B, xiCriticalPhase t*F t^2)-
      (2*(∫ t : ℝ in A..B, xiCriticalPhase t*F t*P t)-
        (∫ t : ℝ in A..B, xiCriticalPhase t*P t^2))‖ ≤
      ∫ t in Icc A B, ‖F t-P t‖^2 := by
  let S := Icc A B
  have hθ : ContinuousOn xiCriticalPhase S :=
    (continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)).continuousOn
  have h₁ : IntegrableOn (fun t => xiCriticalPhase t*F t^2) S :=
    (hθ.mul (hf.pow 2)).integrableOn_Icc
  have h₂ : IntegrableOn (fun t => (2 : ℂ)*(xiCriticalPhase t*F t*P t)) S :=
    ((hθ.mul hf).mul hp.continuousOn).integrableOn_Icc.const_mul 2
  have h₃ : IntegrableOn (fun t => xiCriticalPhase t*P t^2) S :=
    (hθ.mul (hp.pow 2).continuousOn).integrableOn_Icc
  simp only [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc]
  have h₂₃ : IntegrableOn (fun t => (2 : ℂ)*(xiCriticalPhase t*F t*P t)-xiCriticalPhase t*P t^2) S := h₂.sub h₃
  rw [← integral_const_mul,← integral_sub h₂ h₃,← integral_sub h₁ h₂₃]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with t
  rw [show xiCriticalPhase t*F t^2-(2*(xiCriticalPhase t*F t*P t)-xiCriticalPhase t*P t^2) =
    xiCriticalPhase t*(F t-P t)^2 by ring,norm_mul,norm_xiCriticalPhase,one_mul,norm_pow]

/-- For every sufficiently short comparable cutoff the full shell error
is four times a single mixed real part, up to a cubic logarithm. -/
theorem zeta_fourth_moment_shell_sub_mixed_le (D : ℝ) (hD : 0 < D) :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ (T : ℝ) (M N : ℕ), T₀ ≤ T →
      1 ≤ M → (M : ℝ) ≤ T → 1 ≤ Real.log N → 10*T ≤ N → (N : ℝ) ≤ 16*T →
      |Real.log M-Real.log T| ≤ D → |Real.log N-Real.log T| ≤ D →
      (∀ t ∈ Icc (T/2) T, 1+2*Real.log M ≤ xiCriticalFrequency t) →
      |(∫ t : ℝ in T/2..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        T*(Real.log T)^4/(4*Real.pi^2)-
        4*(∫ t : ℝ in T/2..T, xiCriticalPhase t*
          xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)*xiCriticalPolynomial M t).re| ≤
        C*T*(1+Real.log T)^3 := by
  obtain ⟨B,T₀,hB,hT₀,hMain⟩ := xiSmoothedZetaSquare_shell_remainder
  obtain ⟨A,_,hA,_,hBounds⟩ := xiSquare_comparable_cutoff_bounds D hD
  refine ⟨2*B+2*A+16,T₀,by positivity,hT₀,?_⟩
  intro T M N hT hM hMT hlog hlo hhi hm hn hgap
  have ht : 1 ≤ T := by linarith only [hT₀,hT]
  have ht' : 0 < T := zero_lt_one.trans_le ht
  let F := fun t : ℝ => xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)
  let P := xiCriticalPolynomial M
  let L := 1+Real.log T
  let X := ∫ t : ℝ in T/2..T, xiCriticalPhase t*F t^2
  let Y := ∫ t : ℝ in T/2..T, xiCriticalPhase t*F t*P t
  let Z := ∫ t : ℝ in T/2..T, xiCriticalPhase t*P t^2
  have hf : ContinuousOn F (Icc (T/2) T) :=
    (xiSmoothedZetaSquare_continuousOn T ht).mono
      (fun t h => ⟨by linarith only [h.1,ht],h.2⟩)
  have hp : Continuous P := subsetPolynomial_continuous _ _
  have hLin : |(X-(2*Y-Z)).re| ≤ A*T*L^3 := by
    apply (Complex.abs_re_le_norm _).trans
    exact (norm_integral_phase_square_linearization_le (by linarith only [ht]) hf hp).trans
      (hBounds M N T ht hM hMT hlog hlo hhi hm hn).2.1
  have hZ : |Z.re| ≤ 8*T*L^3 := by
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ht)
    have hpow : (1+Real.log M)^2 ≤ L^3 :=
      (pow_le_pow_left₀ (by linarith only [Real.log_nonneg hM'])
        (add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hM') hMT) 1) 2).trans
        (pow_le_pow_right₀ hL (by decide))
    exact (Complex.abs_re_le_norm _).trans
      ((norm_integral_xiCriticalPhase_mul_polynomial_sq_log_two M T ht' hgap).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hMT (by norm_num)) hpow (sq_nonneg _) (by positivity)))
  rw [zeta_fourth_moment_shell_reflection T ht]
  let J := ∫ t : ℝ in T/2..T, ‖F t‖^2
  let O := T*(Real.log T)^4/(8*Real.pi^2)
  have hj : |J-O| ≤ B*T*L^3 := hMain T hT
  change |2*J+2*X.re-T*(Real.log T)^4/(4*Real.pi^2)-4*Y.re| ≤ (2*B+2*A+16)*T*L^3
  rw [show T*(Real.log T)^4/(4*Real.pi^2) = 2*O by dsimp [O]; ring]
  rw [two_mul,sub_re,sub_re,add_re] at hLin
  rw [abs_le] at hj hLin hZ ⊢
  constructor <;> linarith only [hj.1,hj.2,hLin.1,hLin.2,hZ.1,hZ.2]

end Legendre.Zeta
