/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.ZetaFourthMomentShortInterval
public import Legendre.Layer4.FourthMoment.WeightedPrimitive
public import Mathlib.Analysis.SpecialFunctions.Bernstein

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Filter Density Density.Moment
open scoped Topology

/-- The fourth moment on a moving window has the same leading density against
any continuously differentiable weight on the rescaled unit interval. -/
theorem zeta_fourth_moment_weighted_short_interval_remainder_inverse_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (T H : ℝ) (w : ℝ → ℝ), 2 ≤ T → 0 < H → H ≤ T →
      ContDiff ℝ 1 w →
      |(∫ x : ℝ in 0..1, w x*‖riemannZeta ((1/2 : ℂ)+((T+H*x : ℝ) : ℂ)*I)‖^4)-
        (Real.log T)^4/(2*Real.pi^2)*(∫ x : ℝ in 0..1, w x)| ≤
        C*(T/H)*(1+Real.log T)^3*(|w 1|+(∫ x : ℝ in 0..1, |deriv w x|)) := by
  obtain ⟨C,hC,hMoment⟩ := zeta_fourth_moment_short_interval_cubic_remainder
  refine ⟨C,hC,?_⟩
  intro T H w hT hH hHT hw
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4
  let q := (Real.log T)^4/(2*Real.pi^2)
  let g := fun x : ℝ => f (T+H*x)-q
  let K := C*(T/H)*(1+Real.log T)^3
  have hf : Continuous f := zeta_critical_continuous.norm.pow 4
  have hfc : Continuous (fun x : ℝ => f (T+H*x)) :=
    hf.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hg : Continuous g := hfc.sub continuous_const
  have hk (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |∫ y in 0..x, g y| ≤ K := by
    have hin := hMoment T (H*x) hT (mul_nonneg hH.le hx.1) (mul_le_of_le_one_right hH.le hx.2 |>.trans hHT)
    have he : H*(∫ y in 0..x, g y) = (∫ t in T..T+H*x, f t)-H*x*q := by
      dsimp only [g]
      rw [intervalIntegral.integral_sub (hfc.intervalIntegrable 0 x) intervalIntegrable_const,
        mul_sub,← smul_eq_mul H (∫ y : ℝ in 0..x, f (T+H*y)),
        intervalIntegral.smul_integral_comp_add_mul,intervalIntegral.integral_const]
      simp [smul_eq_mul]
      ring
    have hh : |H*(∫ y in 0..x, g y)| ≤ C*T*(1+Real.log T)^3 := by
      rw [he]
      change |(∫ t in T..T+H*x, f t)-H*x*(Real.log T)^4/(2*Real.pi^2)| ≤ _ at hin
      simpa only [q,mul_div_assoc] using hin
    rw [abs_mul,abs_of_pos hH] at hh
    exact ((le_div_iff₀ hH).2 (by simpa only [mul_comm H] using hh)).trans_eq (by dsimp [K]; ring)
  have hIBP := abs_integral_mul_le_of_bounded_primitive (by norm_num : (0 : ℝ) ≤ 1) hg hw hk
  have he : (∫ x : ℝ in 0..1, w x*g x) =
      (∫ x : ℝ in 0..1, w x*f (T+H*x))-q*(∫ x : ℝ in 0..1, w x) := by
    simp_rw [g,mul_sub,mul_comm _ q]
    have hleft : Continuous (fun x : ℝ => w x*f (T+H*x)) := hw.continuous.mul hfc
    have hright : Continuous (fun x : ℝ => q*w x) := continuous_const.mul hw.continuous
    rw [intervalIntegral.integral_sub (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
  rw [he] at hIBP
  exact hIBP

/-- A fixed smooth weight on the rescaled window has the limiting constant
density `1/(2π²)` whenever the moving interval is above the error scale. -/
theorem tendsto_zeta_fourth_moment_weighted_short_interval_inverse_log {H w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ x : ℝ in 0..1,
      w x*‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*I)‖^4)/(Real.log T)^4)
      atTop (𝓝 ((1/(2*Real.pi^2))*(∫ x : ℝ in 0..1, w x))) := by
  obtain ⟨C,hC,hbound⟩ := zeta_fourth_moment_weighted_short_interval_remainder_inverse_log
  let V := |w 1|+(∫ x : ℝ in 0..1, |deriv w x|)
  have hV : 0 ≤ V := add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg
    (by norm_num) (fun _ _ => abs_nonneg _))
  apply tendsto_iff_dist_tendsto_zero.2
  have hUpper := (tendsto_const_nhds (x := 8*C*V)).mul hLength
  rw [mul_zero] at hUpper
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hUpper
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hH]
    with T hT hlog ⟨hHp,hHT⟩
  let L := Real.log T
  let J := ∫ x : ℝ in 0..1, w x*‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*I)‖^4
  let A := ∫ x : ℝ in 0..1, w x
  let q : ℝ := (2*Real.pi^2)⁻¹
  have hLp : 0 < L := zero_lt_one.trans_le hlog
  have hden : 0 < L^4 := pow_pos hLp _
  have hT₀ : 0 ≤ T := by linarith only [hT]
  have hRatio : 0 ≤ T/H T := div_nonneg hT₀ hHp.le
  have he : J/L^4-q*A = (J-(q*A)*L^4)/L^4 := by
    rw [sub_div,mul_div_cancel_right₀ _ hden.ne']
  rw [Real.dist_eq,show 1/(2*Real.pi^2) = q by simp [q,one_div]]
  change |J/L^4-q*A| ≤ (8*C*V)*((T/H T)*L^(-1 : ℝ))
  rw [he,abs_div,abs_of_pos hden]
  have hB : |J-(q*A)*L^4| ≤ C*(T/H T)*(1+L)^3*V := by
    convert hbound T (H T) w hT hHp hHT hw using 2
    dsimp [q,L,A]
    ring
  calc
    _ ≤ C*(T/H T)*(1+L)^3*V/L^4 := div_le_div_of_nonneg_right hB hden.le
    _ = C*(T/H T)*V*((1+L)^3/L^4) := by ring
    _ ≤ C*(T/H T)*V*(8*L^(-1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (one_add_cube_div_fourth_le hlog) (by positivity)
    _ = _ := by ring


open scoped unitInterval in
private theorem exists_smooth_approximation_unit_interval {w : ℝ → ℝ} (hw : Continuous w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 1 v ∧ ∀ x ∈ Icc (0 : ℝ) 1, |v x-w x| ≤ δ := by
  let W : C(I, ℝ) := ⟨fun x => w x,hw.comp continuous_subtype_val⟩
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.1 (bernsteinApproximation_uniform W)) δ hδ).exists
  let v : ℝ → ℝ := fun x => ∑ k : Fin (n+1),
    ((n.choose k : ℝ)*x^(k : ℕ)*(1-x)^(n-(k : ℕ)))*W (bernstein.z k)
  have hv : ContDiff ℝ 1 v := by
    dsimp only [v]
    apply ContDiff.sum
    intro k hk
    fun_prop
  refine ⟨v,hv,?_⟩
  intro x hx
  let x' : I := ⟨x,hx⟩
  have he : bernsteinApproximation n W x' = v x := by
    rw [bernsteinApproximation.apply]
    simp only [v,bernstein_apply,x',smul_eq_mul]
  have hh := (ContinuousMap.dist_apply_le_dist (f := bernsteinApproximation n W) (g := W) x').trans hn.le
  rw [he,Real.dist_eq] at hh
  exact hh

/-- The rescaled fourth-moment measures on the unit interval converge
against every continuous weight to constant density `1/(2π²)`. -/
theorem tendsto_zeta_fourth_moment_continuous_short_interval_inverse_log {H w : ℝ → ℝ}
    (hw : Continuous w) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ x : ℝ in 0..1,
      w x*‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*I)‖^4)/(Real.log T)^4)
      atTop (𝓝 ((1/(2*Real.pi^2))*(∫ x : ℝ in 0..1, w x))) := by
  let q : ℝ := 1/(2*Real.pi^2)
  have hq : 0 < q := by dsimp [q]; positivity
  let p : ℝ → ℝ → ℝ := fun T x =>
    ‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*I)‖^4/(Real.log T)^4
  have hp (T : ℝ) : Continuous (p T) :=
    (zeta_critical_continuous.norm.pow 4 |>.comp
      (continuous_const.add (continuous_const.mul continuous_id))).div_const _
  have hp₀ (T x : ℝ) : 0 ≤ p T x := div_nonneg (pow_nonneg (norm_nonneg _) _) (by positivity)
  let F : (ℝ → ℝ) → ℝ → ℝ := fun v T => ∫ x : ℝ in 0..1, v x*p T x
  let G : (ℝ → ℝ) → ℝ := fun v => q*(∫ x : ℝ in 0..1, v x)
  have hF (v : ℝ → ℝ) : F v = fun T =>
      (∫ x : ℝ in 0..1, v x*‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*I)‖^4)/(Real.log T)^4 := by
    funext T
    simp only [F,p,← mul_div_assoc,intervalIntegral.integral_div]
  have hSmooth (v : ℝ → ℝ) (hv : ContDiff ℝ 1 v) :
      Tendsto (F v) atTop (𝓝 (G v)) := by
    simp_rw [hF,G,q]
    exact tendsto_zeta_fourth_moment_weighted_short_interval_inverse_log hv hH hLength
  let M : ℝ → ℝ := fun T => ∫ x : ℝ in 0..1, p T x
  have hMass : Tendsto M atTop (𝓝 q) := by
    have h := hSmooth (fun _ => 1) contDiff_const
    simpa only [M,F,G,one_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using h
  have hMassBound : ∀ᶠ T in atTop, M T < q+1 := hMass.eventually_lt_const (by linarith)
  suffices hlim : Tendsto (F w) atTop (𝓝 (G w)) by
    simpa only [hF,G,q] using hlim
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(4*(2*q+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨v,hv,hClose⟩ := exists_smooth_approximation_unit_interval hw hδ
  filter_upwards [hMassBound,(Metric.tendsto_nhds.1 (hSmooth v hv)) (ε/2) (by positivity)]
    with T hM hDiff
  have hAB : (0 : ℝ) ≤ 1 := zero_le_one
  have hFV : |F w T-F v T| ≤ δ*M T := by
    have hiw : IntervalIntegrable (fun x => w x*p T x) volume 0 1 :=
      (hw.mul (hp T)).intervalIntegrable 0 1
    have hiv : IntervalIntegrable (fun x => v x*p T x) volume 0 1 :=
      (hv.continuous.mul (hp T)).intervalIntegrable 0 1
    rw [show F w T-F v T = ∫ x : ℝ in 0..1, (w x-v x)*p T x by
      simp only [F,sub_mul,intervalIntegral.integral_sub hiw hiv]]
    rw [show δ*M T = ∫ x : ℝ in 0..1, δ*p T x by rw [intervalIntegral.integral_const_mul]]
    refine (intervalIntegral.abs_integral_le_integral_abs hAB).trans ?_
    have ha : Continuous (fun x => |(w x-v x)*p T x|) := ((hw.sub hv.continuous).mul (hp T)).abs
    have hb : Continuous (fun x => δ*p T x) := continuous_const.mul (hp T)
    apply intervalIntegral.integral_mono_on hAB (ha.intervalIntegrable 0 1) (hb.intervalIntegrable 0 1)
    intro x hx
    rw [abs_mul,abs_of_nonneg (hp₀ T x),abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hClose x hx) (hp₀ T x)
  have hGV : |G v-G w| ≤ q*δ := by
    dsimp only [G]
    rw [← mul_sub,abs_mul,abs_of_pos hq,← intervalIntegral.integral_sub
      (hv.continuous.intervalIntegrable 0 1) (hw.intervalIntegrable 0 1)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    refine (intervalIntegral.abs_integral_le_integral_abs hAB).trans ?_
    have ha : Continuous (fun x => |v x-w x|) := (hv.continuous.sub hw).abs
    calc
      _ ≤ ∫ _x : ℝ in 0..1, δ :=
        intervalIntegral.integral_mono_on hAB (ha.intervalIntegrable 0 1)
          intervalIntegrable_const hClose
      _ = _ := by simp [smul_eq_mul]
  have hVdiff : |F v T-G v| < ε/2 := by simpa only [Real.dist_eq] using hDiff
  rw [Real.dist_eq,show F w T-G w = (F w T-F v T)+((F v T-G v)+(G v-G w)) by ring]
  calc
    _ ≤ |F w T-F v T|+(|F v T-G v|+|G v-G w|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ < δ*(q+1)+(ε/2+q*δ) :=
      add_lt_add (hFV.trans_lt (mul_lt_mul_of_pos_left hM hδ)) (add_lt_add_of_lt_of_le hVdiff hGV)
    _ = 3*ε/4 := by
      have hd : δ*(2*q+1) = ε/4 := by dsimp only [δ]; field_simp
      linarith only [hd]
    _ < ε := by linarith only [hε]

/-- Specialization to the square-root logarithmic window. -/
theorem zeta_fourth_moment_weighted_short_interval_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ (T H : ℝ) (w : ℝ → ℝ), 2 ≤ T → 0 < H → H ≤ T →
      ContDiff ℝ 1 w →
      |(∫ x : ℝ in 0..1, w x*‖riemannZeta ((1/2 : ℂ)+((T+H*x : ℝ) : ℂ)*I)‖^4)-
        (Real.log T)^4/(2*Real.pi^2)*(∫ x : ℝ in 0..1, w x)| ≤
        C*(T/H)*(1+Real.log T)^(7/2 : ℝ)*(|w 1|+(∫ x : ℝ in 0..1, |deriv w x|)) := by
  obtain ⟨C,hC,h⟩ := zeta_fourth_moment_weighted_short_interval_remainder_inverse_log
  refine ⟨C,hC,?_⟩
  intro T H w ht hh hht hw
  have ht₀ : 0 < T := by linarith
  have hL : 1 ≤ 1+Real.log T := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hV : 0 ≤ |w 1|+(∫ x : ℝ in 0..1, |deriv w x|) :=
    add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _))
  apply (h T H w ht hh hht hw).trans
  apply mul_le_mul_of_nonneg_right _ hV
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

/-- Specialization to the square-root logarithmic window. -/
theorem tendsto_zeta_fourth_moment_weighted_short_interval {H w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ x : ℝ in 0..1,
      w x*‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*I)‖^4)/(Real.log T)^4)
      atTop (𝓝 ((1/(2*Real.pi^2))*(∫ x : ℝ in 0..1, w x))) :=
  tendsto_zeta_fourth_moment_weighted_short_interval_inverse_log hw hH (tendsto_inverse_log_window_of_sqrt hH hLength)

/-- Specialization to the square-root logarithmic window. -/
theorem tendsto_zeta_fourth_moment_continuous_short_interval {H w : ℝ → ℝ}
    (hw : Continuous w) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ x : ℝ in 0..1,
      w x*‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*I)‖^4)/(Real.log T)^4)
      atTop (𝓝 ((1/(2*Real.pi^2))*(∫ x : ℝ in 0..1, w x))) :=
  tendsto_zeta_fourth_moment_continuous_short_interval_inverse_log hw hH (tendsto_inverse_log_window_of_sqrt hH hLength)

end Legendre.Zeta
