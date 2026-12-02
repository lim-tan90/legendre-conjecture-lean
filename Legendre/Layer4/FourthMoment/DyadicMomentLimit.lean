/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.ZetaFourthMomentSharp

@[expose] public section
namespace Legendre.Density.Moment

open MeasureTheory Set Filter
open scoped Topology

private theorem tendsto_log_const_mul_div_log {p : ℝ} (hp : 0 < p) :
    Tendsto (fun T : ℝ => Real.log (p*T)/Real.log T) atTop (𝓝 1) := by
  have hz : Tendsto (fun T : ℝ => Real.log p*(Real.log T)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (tendsto_const_nhds (x := Real.log p)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have h := hz.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hl := Real.log_pos hT
  rw [Real.log_mul hp.ne' (zero_lt_one.trans hT).ne',add_div,div_self hl.ne',div_eq_mul_inv]

/-- A normalized dyadic shell limit gives twice that limit for the cumulative
integral if the cumulative integrals obey a uniform upper bound. -/
theorem tendsto_integral_fourth_log_of_shell {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {C c : ℝ} (hC : 0 < C) (hc : 0 ≤ c)
    (hbound : ∀ T : ℝ, 2 ≤ T → (∫ t : ℝ in 0..T, f t) ≤ C*T*(Real.log T)^4)
    (hshell : Tendsto (fun T : ℝ => (∫ t : ℝ in T/2..T, f t)/(T*(Real.log T)^4))
      atTop (𝓝 c)) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in 0..T, f t)/(T*(Real.log T)^4)) atTop (𝓝 (2*c)) := by
  let p : ℕ → ℝ := fun j => (1/2 : ℝ)^j
  let K := fun T : ℝ => T*(Real.log T)^4
  let P := fun j T => (∫ t : ℝ in (p j*T)..T, f t)/K T
  have hp (j : ℕ) : 0 < p j := pow_pos (by norm_num) j
  have hscale (j : ℕ) : Tendsto (fun T : ℝ => p j*T) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (hp j) tendsto_id
  have hK (T : ℝ) (hT : 2 ≤ T) : 0 < K T :=
    mul_pos (by linarith only [hT]) (pow_pos (Real.log_pos (by linarith only [hT])) _)
  have hP (j : ℕ) : Tendsto (P j) atTop (𝓝 (2*c*(1-p j))) := by
    induction j with
    | zero => simp [P,p]
    | succ j ih =>
      have hterm := hshell.comp (hscale j)
      have hcoef := ((tendsto_log_const_mul_div_log (hp j)).pow 4).const_mul (p j)
      simp only [one_pow,mul_one] at hcoef
      have h := ih.add (hterm.mul hcoef)
      rw [show 2*c*(1-p j)+c*p j = 2*c*(1-p (j+1)) by dsimp only [p]; rw [pow_succ]; ring] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop (2 : ℝ), (hscale j).eventually_ge_atTop 2] with T hT hPT
      have hQ := (hK (p j*T) hPT).ne'
      have hT₀ : T ≠ 0 := by linarith only [hT]
      have hlog₀ := (Real.log_pos (show 1 < T by linarith only [hT])).ne'
      have hL (j : ℕ) : p (j+1)*T = p j*T/2 := by dsimp only [p]; rw [pow_succ]; ring
      have he := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) (p (j+1)*T) (p j*T)) (hf.intervalIntegrable (μ := volume) (p j*T) T)
      have hratio : p j*(Real.log (p j*T)/Real.log T)^4 = K (p j*T)/K T := by
        dsimp only [K]
        rw [div_pow]
        field_simp [hT₀,hlog₀]
      change P j T+((∫ t : ℝ in (p j*T)/2..p j*T, f t)/K (p j*T))*
        (p j*(Real.log (p j*T)/Real.log T)^4) = P (j+1) T
      rw [hratio,← mul_div_assoc,div_mul_cancel₀ _ hQ]
      dsimp only [P]
      rw [← hL,← add_div,add_comm,he]
  have hpZ : Tendsto p atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₂ : 0 < ε/2 := by linarith
  have hSmall : ∃ j : ℕ, (C+2*c)*p j < ε/2 := by
    have hz := hpZ.const_mul (C+2*c)
    rw [mul_zero] at hz
    exact (hz.eventually (eventually_lt_nhds hε₂)).exists
  obtain ⟨j,hj⟩ := hSmall
  have hEvt := (Metric.tendsto_nhds.1 (hP j)) (ε/2) hε₂
  filter_upwards [hEvt,eventually_ge_atTop (2 : ℝ),(hscale j).eventually_ge_atTop 2] with T hA hT hJT
  let x := p j*T
  let R := (∫ t : ℝ in 0..x, f t)/K T
  have hT₀ : 0 < T := by linarith only [hT]
  have hP₁ : p j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hxT : x ≤ T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP₁ hT₀.le
  have hlog : (Real.log x)^4 ≤ (Real.log T)^4 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hJT]))
      (Real.log_le_log (by linarith only [hJT]) hxT) _
  have hRn : 0 ≤ R := div_nonneg (intervalIntegral.integral_nonneg_of_forall (by linarith only [hJT]) hn) (hK T hT).le
  have hR : R ≤ C*p j := by
    apply (div_le_div_of_nonneg_right (hbound x hJT) (hK T hT).le).trans
    apply (div_le_iff₀ (hK T hT)).2
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C*x by positivity)
    dsimp only [x,K] at *
    exact h.trans_eq (by ring)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 x) (hf.intervalIntegrable (μ := volume) x T)
  have hpR : (∫ t : ℝ in 0..T, f t)/K T = R+P j T := by
    dsimp only [R,P,x]
    rw [← add_div,he]
  change dist ((∫ t : ℝ in 0..T, f t)/K T) (2*c) < ε
  rw [hpR,Real.dist_eq]
  rw [Real.dist_eq] at hA
  have hEq : R+P j T-2*c = (P j T-2*c*(1-p j))+(R-2*c*p j) := by ring
  rw [hEq]
  apply (abs_add_le _ _).trans_lt
  have htail : |R-2*c*p j| ≤ (C+2*c)*p j := by
    have hPos : 0 ≤ 2*c*p j := by positivity
    have h := abs_sub_le R 0 (2*c*p j)
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg hRn,abs_of_nonneg hPos] at h
    exact h.trans ((add_le_add_left hR (2*c*p j)).trans_eq (by ring))
  linarith only [hA,htail,hj]

end Legendre.Density.Moment
