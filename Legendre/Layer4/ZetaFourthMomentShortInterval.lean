/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.ZetaFourthMomentInghamRemainder

@[expose] public section
namespace Legendre.Zeta

open Complex Filter MeasureTheory
open scoped Topology

private theorem rpow_seven_halves_le_of_le_double {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X ≤ 2*Y) :
    X^(7/2 : ℝ) ≤ 16*Y^(7/2 : ℝ) := by
  calc
    _ ≤ (2*Y)^(7/2 : ℝ) := Real.rpow_le_rpow hX hXY (by norm_num)
    _ = (2 : ℝ)^(7/2 : ℝ)*Y^(7/2 : ℝ) := Real.mul_rpow (by norm_num) hY
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY _)
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (7/2 : ℝ) ≤ (4 : ℕ) by norm_num)
      simpa only [Real.rpow_natCast,show (2 : ℝ)^4 = 16 by norm_num] using h

/-- The main term on a moving interval is its length times the fourth power
of the logarithm of the initial height. The error is uniform in the length. -/
theorem zeta_fourth_moment_short_interval_cubic_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : ℝ, 2 ≤ T → 0 ≤ H → H ≤ T →
      |(∫ t : ℝ in T..T+H, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        H*(Real.log T)^4/(2*Real.pi^2)| ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨B,hB,hGlobal⟩ := zeta_fourth_moment_ingham_cubic_remainder
  let q : ℝ := (2*Real.pi^2)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4
  have hf : Continuous f := Density.Moment.zeta_critical_continuous.norm.pow 4
  let A := fun t => ∫ u in 0..t, f u
  let F := fun t => q*t*(Real.log t)^4
  let L := fun t => 1+Real.log t
  refine ⟨17*B+8*q,by positivity,?_⟩
  intro T H hT hH hHT
  let U := T+H
  have ht : 0 < T := by linarith only [hT]
  have hTU : T ≤ U := le_add_of_nonneg_right hH
  have hu : 0 < U := ht.trans_le hTU
  have hUT : U ≤ 2*T := by dsimp [U]; linarith only [hHT]
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT])
  have hlogTU := Real.log_le_log ht hTU
  have hL : 1 ≤ L T := by dsimp [L]; linarith only [hlog]
  have hLp : 0 ≤ L T := zero_le_one.trans hL
  have hLogDiff : |Real.log U-Real.log T| ≤ H/T := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlogTU),← Real.log_div hu.ne' ht.ne']
    calc
      _ ≤ U/T-1 := Real.log_le_sub_one_of_pos (div_pos hu ht)
      _ = _ := by dsimp only [U]; field_simp; ring
  have hlogU : Real.log U ≤ L T := by
    have hratio : H/T ≤ 1 := (div_le_one ht).2 hHT
    have hd := (abs_le.mp hLogDiff).2
    dsimp only [L]
    linarith only [hratio,hd]
  have h4 := abs_fourth_pow_sub_le (hlog.trans hlogTU) hlog hlogU
    (show Real.log T ≤ L T by dsimp [L]; linarith) hLogDiff
  have hU0 : 0 ≤ L U := by dsimp [L]; linarith only [hlog.trans hlogTU]
  have hL4 : (L U)^3 ≤ 8*(L T)^3 := by
    have hh : L U ≤ 2*L T := by
      dsimp only [L] at hL hlogU ⊢
      linarith only [hL,hlogU]
    exact (pow_le_pow_left₀ hU0 hh 3).trans_eq (by ring)
  have hE (t : ℝ) (ht : 2 ≤ t) : |A t-F t| ≤ B*t*(L t)^3 := by
    have hh := hGlobal t ht
    simpa only [A,F,L,f,q,show ∀ x : ℝ, (2*Real.pi^2)⁻¹*x*(Real.log x)^4=
      x*(Real.log x)^4/(2*Real.pi^2) by intro x; ring] using hh
  have hEU : |A U-F U| ≤ (16*B)*T*(L T)^3 := by
    refine (hE U (hT.trans hTU)).trans ?_
    have hh := mul_le_mul hUT hL4 (pow_nonneg hU0 _) (by positivity)
    calc
      _ = B*(U*(L U)^3) := by ring
      _ ≤ B*((2*T)*(8*(L T)^3)) := mul_le_mul_of_nonneg_left hh hB.le
      _ = _ := by ring
  have hF : |(F U-F T)-q*H*(Real.log T)^4| ≤ 8*q*H*(L T)^3 := by
    have he : (F U-F T)-q*H*(Real.log T)^4 = q*U*((Real.log U)^4-(Real.log T)^4) := by
      dsimp only [F,U]
      ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ q*U)]
    have hfactor : q*U ≤ q*(2*T) := mul_le_mul_of_nonneg_left hUT hq.le
    calc
      _ ≤ (q*(2*T))*(4*(H/T)*(L T)^3) := mul_le_mul hfactor h4 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have hF' : |(F U-F T)-q*H*(Real.log T)^4| ≤ (8*q)*T*(L T)^3 := by
    refine hF.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHT (by positivity)) (by positivity)
  let J := ∫ t in T..U, f t
  have hJ : A T+J = A U := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 T) (hf.intervalIntegrable (μ := volume) T U)
  have he : J-q*H*(Real.log T)^4 =
      ((A U-F U)-(A T-F T))+((F U-F T)-q*H*(Real.log T)^4) := by rw [← hJ]; ring
  change |J-H*(Real.log T)^4/(2*Real.pi^2)| ≤ _
  rw [show H*(Real.log T)^4/(2*Real.pi^2) = q*H*(Real.log T)^4 by dsimp [q]; ring,he]
  have hh := (abs_sub _ _).trans (add_le_add hEU (hE T hT))
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ ((16*B)*T*(L T)^3+B*T*(L T)^3)+(8*q)*T*(L T)^3 :=
      add_le_add hh hF'
    _ = _ := by ring

/-- The former uniform estimate follows by relaxing the logarithmic exponent. -/
theorem zeta_fourth_moment_short_interval_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : ℝ, 2 ≤ T → 0 ≤ H → H ≤ T →
      |(∫ t : ℝ in T..T+H, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        H*(Real.log T)^4/(2*Real.pi^2)| ≤ C*T*(1+Real.log T)^(7/2 : ℝ) := by
  obtain ⟨C,hC,h⟩ := zeta_fourth_moment_short_interval_cubic_remainder
  refine ⟨C,hC,?_⟩
  intro T H hT hH hHT
  apply (h T H hT hH hHT).trans
  have ht : 1 ≤ T := by linarith
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (zero_le_one.trans ht))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Real.log_nonneg ht)) (by norm_num)

/-- Above one, dividing the seven-halves logarithmic error by the fourth
power leaves at most sixteen times the inverse square root. -/
theorem one_add_rpow_seven_halves_div_fourth_le {L : ℝ} (hL : 1 ≤ L) :
    (1+L)^(7/2 : ℝ)/L^4 ≤ 16*L^(-(1/2 : ℝ)) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlo : (1+L)^(7/2 : ℝ) ≤ 16*L^(7/2 : ℝ) :=
    rpow_seven_halves_le_of_le_double (by positivity) hLp.le (by linarith only [hL])
  have he : L^(7/2 : ℝ)/L^4 = L^(-(1/2 : ℝ)) := by
    rw [← Real.rpow_natCast L 4,← Real.rpow_sub hLp]
    norm_num
  exact (div_le_div_of_nonneg_right hlo (by positivity)).trans_eq (by
    rw [mul_div_assoc,he])

/-- Normalizing the cubic logarithm by the fourth power costs one inverse logarithm. -/
theorem one_add_cube_div_fourth_le {L : ℝ} (hL : 1 ≤ L) :
    (1+L)^3/L^4 ≤ 8*L^(-1 : ℝ) := by
  have hLp := zero_lt_one.trans_le hL
  rw [Real.rpow_neg_one]
  apply (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show 1+L ≤ 2*L by linarith only [hL]) 3) (by positivity)).trans_eq
  field_simp
  ring

/-- Windows above the old error scale also satisfy the inverse-log criterion. -/
theorem tendsto_inverse_log_window_of_sqrt {H : ℝ → ℝ}
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (h : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ h
  · filter_upwards [hH,eventually_ge_atTop (1 : ℝ)] with T ht ht₁
    exact mul_nonneg (div_nonneg (zero_le_one.trans ht₁) ht.1.le) (Real.rpow_nonneg (Real.log_nonneg ht₁) _)
  · filter_upwards [hH,eventually_ge_atTop (0 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T ht ht₀ hl
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
      (div_nonneg ht₀ ht.1.le)

/-- The normalized error is proportional to the height divided by the
length and to the inverse of the logarithm. -/
theorem zeta_fourth_moment_short_interval_cubic_relative_error :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : ℝ, 2 ≤ T → 1 ≤ Real.log T → 0 < H → H ≤ T →
      |(∫ t : ℝ in T..T+H, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/
        (H*(Real.log T)^4)-1/(2*Real.pi^2)| ≤
        C*(T/H)*(Real.log T)^(-1 : ℝ) := by
  obtain ⟨B,hB,h⟩ := zeta_fourth_moment_short_interval_cubic_remainder
  refine ⟨8*B,by positivity,?_⟩
  intro T H hT hL hH hHT
  let J := ∫ t : ℝ in T..T+H, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4
  let L := Real.log T
  let q : ℝ := (2*Real.pi^2)⁻¹
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hT₀ : 0 ≤ T := by linarith only [hT]
  have hd : 0 < H*L^4 := by positivity
  have hj : |J-q*(H*L^4)| ≤ B*T*(1+L)^3 := by
    have hh := h T H hT hH.le hHT
    convert hh using 2
    dsimp [q,L]
    ring
  change |J/(H*L^4)-1/(2*Real.pi^2)| ≤ _
  rw [show 1/(2*Real.pi^2) = q by simp [q,one_div]]
  rw [show J/(H*L^4)-q = (J-q*(H*L^4))/(H*L^4) by
      rw [sub_div,mul_div_cancel_right₀ _ hd.ne'],abs_div,abs_of_pos hd]
  have hRatio := one_add_cube_div_fourth_le (L := L) hL
  calc
    _ ≤ (B*T*(1+L)^3)/(H*L^4) := div_le_div_of_nonneg_right hj hd.le
    _ = B*(T/H)*((1+L)^3/L^4) := by ring
    _ ≤ B*(T/H)*(8*L^(-1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hRatio
        (by positivity)
    _ = _ := by ring

/-- Relative error in the original square-root logarithmic scale. -/
theorem zeta_fourth_moment_short_interval_relative_error :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : ℝ, 2 ≤ T → 1 ≤ Real.log T → 0 < H → H ≤ T →
      |(∫ t : ℝ in T..T+H, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/
        (H*(Real.log T)^4)-1/(2*Real.pi^2)| ≤
        C*(T/H)*(Real.log T)^(-(1/2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := zeta_fourth_moment_short_interval_cubic_relative_error
  refine ⟨C,hC,?_⟩
  intro T H hT hL hH hHT
  have ht : 0 < T := by linarith
  exact (h T H hT hL hH hHT).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity))

/-- A moving positive window has the Ingham coefficient if the height divided
by its length times the square root of the logarithm tends to zero. -/
theorem tendsto_zeta_fourth_moment_short_interval {H : ℝ → ℝ}
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2))) := by
  obtain ⟨C,hC,h⟩ := zeta_fourth_moment_short_interval_relative_error
  apply tendsto_iff_dist_tendsto_zero.2
  have hUpper := (tendsto_const_nhds (x := C)).mul hLength
  rw [mul_zero] at hUpper
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hUpper
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hH]
    with T ht hlog hsize
  simpa only [Real.dist_eq,mul_assoc] using h T (H T) ht hlog hsize.1 hsize.2

/-- A moving positive window has the Ingham coefficient if the height divided
by its length times the logarithm tends to zero. -/
theorem tendsto_zeta_fourth_moment_cubic_window {H : ℝ → ℝ}
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2))) := by
  obtain ⟨C,hC,h⟩ := zeta_fourth_moment_short_interval_cubic_relative_error
  apply tendsto_iff_dist_tendsto_zero.2
  have hUpper := (tendsto_const_nhds (x := C)).mul hLength
  rw [mul_zero] at hUpper
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hUpper
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hH]
    with T ht hlog hsize
  simpa only [Real.dist_eq,mul_assoc] using h T (H T) ht hlog hsize.1 hsize.2

/-- Ingham's short-interval asymptotic holds down to
`T / (log T)^(1 - ε)` for every fixed `ε > 0`. -/
theorem tendsto_zeta_fourth_moment_log_window_cubic {H : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hH : ∀ᶠ T : ℝ in atTop, T/(Real.log T)^(1-ε) ≤ H T ∧ H T ≤ T) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2))) := by
  have hpos : ∀ᶠ T : ℝ in atTop, 0 < T ∧ 0 < Real.log T ∧
      T/(Real.log T)^(1-ε) ≤ H T ∧ H T ≤ T := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hH]
      with T ht hl hw
    exact ⟨by linarith only [ht],zero_lt_one.trans_le hl,hw⟩
  have hH' : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T :=
    hpos.mono fun T ⟨hT,hL,hw,hhi⟩ => ⟨(div_pos hT (Real.rpow_pos_of_pos hL _)).trans_le hw,hhi⟩
  apply tendsto_zeta_fourth_moment_cubic_window hH'
  apply squeeze_zero' _ _ ((tendsto_rpow_neg_atTop hε).comp Real.tendsto_log_atTop)
  · filter_upwards [hpos,hH'] with T h hH₀
    exact mul_nonneg (div_nonneg h.1.le hH₀.1.le) (Real.rpow_nonneg h.2.1.le _)
  · filter_upwards [hpos,hH'] with T ⟨hT,hL,hw,_⟩ hH₀
    have hpow := Real.rpow_pos_of_pos hL (1-ε)
    have hquot : T/H T ≤ (Real.log T)^(1-ε) :=
      (div_le_iff₀ hH₀.1).2 (by
        rw [mul_comm]
        exact (div_le_iff₀ hpow).1 hw)
    calc
      _ ≤ (Real.log T)^(1-ε)*(Real.log T)^(-(1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg hL.le _)
      _ = _ := by simp only [← Real.rpow_add hL,show (1-ε)+ -(1 : ℝ) = -ε by ring,Function.comp_apply]

/-- Ingham's short-interval asymptotic holds down to
`T / (log T)^(1/2 - ε)` for every fixed `ε > 0`. -/
theorem tendsto_zeta_fourth_moment_short_interval_log_window {H : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hH : ∀ᶠ T : ℝ in atTop, T/(Real.log T)^(1/2-ε) ≤ H T ∧ H T ≤ T) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2))) := by
  apply tendsto_zeta_fourth_moment_log_window_cubic (ε := 1/2+ε) (by positivity)
  simpa only [show (1 : ℝ)-(1/2+ε) = 1/2-ε by ring] using hH

end Legendre.Zeta
