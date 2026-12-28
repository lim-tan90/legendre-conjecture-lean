/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.ZetaShortIntervalLargeValues

@[expose] public section
namespace Legendre.Zeta

open Complex Filter MeasureTheory Set Density.Moment
open scoped Topology

/-- The local Hardy--Littlewood second moment has the exact coefficient
on all moving intervals admissible for the fourth-moment asymptotic. -/
theorem tendsto_zeta_second_moment_short_interval_inverse_log {H : ℝ → ℝ}
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2)/
      (H T*Real.log T)) atTop (𝓝 1) := by
  obtain ⟨C,hC,h⟩ := zeta_second_moment_short_interval_remainder
  apply tendsto_iff_dist_tendsto_zero.2
  have hUpper := (tendsto_const_nhds (x := C)).mul hLength
  rw [mul_zero] at hUpper
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hUpper
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hH]
    with T hT hlog ⟨hHp,hHT⟩
  let L := Real.log T
  let J := ∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2
  have hLp : 0 < L := zero_lt_one.trans_le hlog
  have hTp : 0 ≤ T := by linarith only [hT]
  have hd : 0 < H T*L := mul_pos hHp hLp
  have hPow : L⁻¹ ≤ L^(-1 : ℝ) := by
    rw [← Real.rpow_neg_one]
  rw [Real.dist_eq]
  change |J/(H T*L)-1| ≤ C*((T/H T)*L^(-1 : ℝ))
  rw [show J/(H T*L)-1 = (J-H T*L)/(H T*L) by rw [sub_div,div_self hd.ne'],
    abs_div,abs_of_pos hd]
  calc
    _ ≤ C*T/(H T*L) := div_le_div_of_nonneg_right (h T (H T) hT hHp.le hHT) hd.le
    _ = (C*(T/H T))*L⁻¹ := by ring
    _ ≤ (C*(T/H T))*L^(-1 : ℝ) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by ring

/-- The part below squared-norm threshold `(log T)^(3-δ)` contributes a
vanishing fraction of the local fourth moment for every positive `δ`. -/
theorem tendsto_zeta_fourth_moment_below_log_power_inverse_log {H : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t in {t ∈ Icc T (T+H T) |
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2 < (Real.log T)^(3-δ)},
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/(H T*(Real.log T)^4)) atTop (𝓝 0) := by
  have hs := tendsto_zeta_second_moment_short_interval_inverse_log hH hLength
  have hp := (tendsto_rpow_neg_atTop hδ).comp Real.tendsto_log_atTop
  have hUpper := hs.mul hp
  rw [mul_zero] at hUpper
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [hH] with T hsize
    exact div_nonneg (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _)
      (mul_nonneg hsize.1.le (by positivity))
  · filter_upwards [hH,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hsize hlog
    let L := Real.log T
    let s := Icc T (T+H T)
    let f : ℝ → ℝ := fun t => ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2
    let S := {t ∈ s | f t < L^(3-δ)}
    have hf : Continuous f := zeta_critical_continuous.norm.pow 2
    have hS : MeasurableSet S := measurableSet_Icc.inter (measurableSet_lt hf.measurable measurable_const)
    have hSub : S ⊆ s := fun _ ht => ht.1
    have hLp : 0 < L := zero_lt_one.trans_le hlog
    have hU : 0 ≤ L^(3-δ) := Real.rpow_nonneg hLp.le _
    have hab : T ≤ T+H T := le_add_of_nonneg_right hsize.1.le
    have hG : (∫ t in S, f t^2) ≤ L^(3-δ)*(∫ t in s, f t) := by
      have hfi : IntegrableOn f s := hf.continuousOn.integrableOn_Icc
      have hfi₂ : IntegrableOn (fun t => f t^2) s := (hf.pow 2).continuousOn.integrableOn_Icc
      have hini : IntegrableOn (fun t => L^(3-δ)*f t) s := hfi.const_mul _
      have he : (∫ t in S, f t^2) ≤ ∫ t in S, L^(3-δ)*f t := by
        apply setIntegral_mono_on (hfi₂.mono_set hSub) (hini.mono_set hSub) hS
        intro t ht
        exact (pow_two (f t)).le.trans (mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg _))
      refine he.trans ?_
      rw [← integral_const_mul (r := L^(3-δ)) (f := f)]
      apply setIntegral_mono_set hini (Eventually.of_forall fun _ => mul_nonneg hU (sq_nonneg _))
      exact hSub.eventuallySubset
    have hPow : L^(3-δ)/L^4 = L^(-δ)/L := by
      have h₄ : L^4 = L^(4 : ℝ) := by norm_num
      have he : L^(-δ)/L = L^(-δ-1) := by
        calc
          _ = L^(-δ)/L^(1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := (Real.rpow_sub hLp _ _).symm
      rw [he,h₄,← Real.rpow_sub hLp,show 3-δ-4 = -δ-1 by ring]
    change ((∫ t in S, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/(H T*L^4)) ≤
      ((∫ t in T..T+H T, f t)/(H T*L))*L^(-δ)
    dsimp only [f] at hG
    simp only [← pow_mul,show (2 : ℕ)*2=4 by decide] at hG
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    calc
      _ ≤ (L^(3-δ)*(∫ t in s, f t))/(H T*L^4) :=
        div_le_div_of_nonneg_right hG (mul_nonneg hsize.1.le (pow_nonneg hLp.le _))
      _ = ((∫ t in s, f t)/H T)*(L^(3-δ)/L^4) := by ring
      _ = _ := by rw [hPow]; ring

/-- The complementary high-value set carries the full local fourth-moment
main term even when the threshold grows as `(log T)^(3-δ)`. -/
theorem tendsto_zeta_fourth_moment_above_log_power_inverse_log {H : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t in {t ∈ Icc T (T+H T) |
      (Real.log T)^(3-δ) ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2},
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/(H T*(Real.log T)^4))
      atTop (𝓝 (1/(2*Real.pi^2))) := by
  have hFull := tendsto_zeta_fourth_moment_cubic_window hH hLength
  have hLow := tendsto_zeta_fourth_moment_below_log_power_inverse_log hδ hH hLength
  have hlim := hFull.sub hLow
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [hH] with T hsize
  let z : ℝ → ℂ := fun t => riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)
  let I₀ := Icc T (T+H T)
  let u := (Real.log T)^(3-δ)
  let Low := {t ∈ I₀ | ‖z t‖^2 < u}
  let High := {t ∈ I₀ | u ≤ ‖z t‖^2}
  have hLowₘ : MeasurableSet Low := measurableSet_Icc.inter
    (measurableSet_lt (zeta_critical_continuous.norm.pow 2).measurable measurable_const)
  have he : I₀ \ Low = High := by
    ext x
    change (x ∈ I₀ ∧ ¬(x ∈ I₀ ∧ ‖z x‖^2 < u)) ↔ x ∈ I₀ ∧ u ≤ ‖z x‖^2
    aesop
  have hI : IntegrableOn (fun t => ‖z t‖^4) I₀ :=
    (zeta_critical_continuous.norm.pow 4).continuousOn.integrableOn_Icc
  have hAB : T ≤ T+H T := le_add_of_nonneg_right hsize.1.le
  change (∫ t : ℝ in T..T+H T, ‖z t‖^4)/(H T*(Real.log T)^4)-
    (∫ t in Low, ‖z t‖^4)/(H T*(Real.log T)^4) =
      (∫ t in High, ‖z t‖^4)/(H T*(Real.log T)^4)
  rw [← sub_div,intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc,← he]
  exact congrArg (fun r : ℝ => r/(H T*(Real.log T)^4))
    (setIntegral_sdiff hLowₘ hI (fun _ ht => ht.1)).symm

/-- The high-value set carrying the fourth-moment main term occupies at most
a constant times `(log T)^(δ-2)` of the moving interval. -/
theorem eventually_zeta_fourth_moment_above_log_power_measure_le_inverse_log {H : ℝ → ℝ} (δ : ℝ)
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop,
      volume.real {t ∈ Icc T (T+H T) |
        (Real.log T)^(3-δ) ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2} ≤
      2*H T*(Real.log T)^(δ-2) := by
  have hSec := (tendsto_zeta_second_moment_short_interval_inverse_log hH hLength).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hH,hSec,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hsize h2 hlog
  let L := Real.log T
  let z : ℝ → ℂ := fun t => riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)
  let I₀ := Icc T (T+H T)
  let u := L^(3-δ)
  let S := {t ∈ I₀ | u ≤ ‖z t‖^2}
  have hAB : T ≤ T+H T := le_add_of_nonneg_right hsize.1.le
  have hLp : 0 < L := zero_lt_one.trans_le hlog
  have hu : 0 < u := Real.rpow_pos_of_pos hLp _
  have hInt : IntegrableOn (fun t => ‖z t‖^2) I₀ :=
    (zeta_critical_continuous.norm.pow 2).continuousOn.integrableOn_Icc
  have hSi : MeasurableSet S := measurableSet_Icc.inter
    (measurableSet_le measurable_const (zeta_critical_continuous.norm.pow 2).measurable)
  have hSub : S ⊆ I₀ := fun _ ht => ht.1
  have hConst : IntegrableOn (fun _ : ℝ => u) I₀ := continuous_const.continuousOn.integrableOn_Icc
  have hml : u*volume.real S ≤ ∫ t in I₀, ‖z t‖^2 := by
    have h₁ := setIntegral_mono_on (hConst.mono_set hSub) (hInt.mono_set hSub)
      hSi (fun _ ht => ht.2)
    rw [setIntegral_const,smul_eq_mul,mul_comm] at h₁
    exact h₁.trans (setIntegral_mono_set hInt (Eventually.of_forall fun _ => sq_nonneg _) hSub.eventuallySubset)
  have hUpper := (div_lt_iff₀ (mul_pos hsize.1 hLp)).1 h2
  rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] at hUpper
  have hup : u*volume.real S ≤ 2*(H T*L) := hml.trans hUpper.le
  have hPow : L/u = L^(δ-2) := by
    dsimp only [u]
    calc
      _ = L^(1 : ℝ)/L^(3-δ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hLp,show 1-(3-δ) = δ-2 by ring]
  change volume.real S ≤ 2*H T*L^(δ-2)
  calc
    _ ≤ (2*(H T*L))/u := (le_div_iff₀ hu).2 (by simpa only [mul_comm u] using hup)
    _ = 2*H T*(L/u) := by ring
    _ = _ := by rw [hPow]

/-- The ratio of the fourth and second moments forces a large value on
each sufficiently high moving interval, with any squared-norm coefficient
strictly below the ratio of their leading coefficients. -/
theorem eventually_exists_zeta_critical_sq_ge_log_cube_inverse_log {H : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hcq : c < 1/(2*Real.pi^2))
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop, ∃ t ∈ Icc T (T+H T),
      c*(Real.log T)^3 ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2 := by
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2
  let M₂ := fun T : ℝ => (∫ t in T..T+H T, f t)/(H T*Real.log T)
  let M₄ := fun T : ℝ => (∫ t in T..T+H T, f t^2)/(H T*(Real.log T)^4)
  have hf : Continuous f := zeta_critical_continuous.norm.pow 2
  have h₂ : Tendsto M₂ atTop (𝓝 1) := tendsto_zeta_second_moment_short_interval_inverse_log hH hLength
  have h₄ : Tendsto M₄ atTop (𝓝 (1/(2*Real.pi^2))) := by
    simpa only [M₄,f,← pow_mul,show (2 : ℕ)*2=4 by decide] using
      tendsto_zeta_fourth_moment_cubic_window hH hLength
  have hlim := h₄.sub ((tendsto_const_nhds (x := c)).mul h₂)
  rw [mul_one] at hlim
  have hDel : ∀ᶠ T in atTop, c*M₂ T < M₄ T := by
    simpa only [sub_pos] using (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
      hlim (sub_pos.mpr hcq)
  filter_upwards [hH,hDel,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hsize hgt hlog
  let L := Real.log T
  have hLp : 0 < L := zero_lt_one.trans_le hlog
  have hAB : T ≤ T+H T := le_add_of_nonneg_right hsize.1.le
  by_contra! hNone
  have he : (∫ t in T..T+H T, f t^2) ≤ c*L^3*(∫ t in T..T+H T, f t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hAB ((hf.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable _ _)
    intro t ht
    change f t^2 ≤ c*L^3*f t
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hNone t ht).le (sq_nonneg _)
  have hle : M₄ T ≤ c*M₂ T := by
    change (∫ t : ℝ in T..T+H T, f t^2)/(H T*L^4) ≤ c*((∫ t : ℝ in T..T+H T, f t)/(H T*L))
    refine (div_le_div_of_nonneg_right he (mul_nonneg hsize.1.le (pow_nonneg hLp.le _))).trans_eq ?_
    field_simp [hLp.ne',hsize.1.ne']
  exact (not_lt_of_ge hle) hgt

/-- Specialization to the square-root logarithmic window. -/
theorem tendsto_zeta_second_moment_short_interval {H : ℝ → ℝ}
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2)/
      (H T*Real.log T)) atTop (𝓝 1) :=
  tendsto_zeta_second_moment_short_interval_inverse_log hH (tendsto_inverse_log_window_of_sqrt hH hLength)

/-- Specialization to the square-root logarithmic window. -/
theorem tendsto_zeta_fourth_moment_below_log_power {H : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t in {t ∈ Icc T (T+H T) |
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2 < (Real.log T)^(3-δ)},
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/(H T*(Real.log T)^4)) atTop (𝓝 0) :=
  tendsto_zeta_fourth_moment_below_log_power_inverse_log hδ hH (tendsto_inverse_log_window_of_sqrt hH hLength)

/-- Specialization to the square-root logarithmic window. -/
theorem tendsto_zeta_fourth_moment_above_log_power {H : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t in {t ∈ Icc T (T+H T) |
      (Real.log T)^(3-δ) ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2},
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)/(H T*(Real.log T)^4))
      atTop (𝓝 (1/(2*Real.pi^2))) :=
  tendsto_zeta_fourth_moment_above_log_power_inverse_log hδ hH (tendsto_inverse_log_window_of_sqrt hH hLength)

/-- Specialization to the square-root logarithmic window. -/
theorem eventually_zeta_fourth_moment_above_log_power_measure_le {H : ℝ → ℝ} (δ : ℝ)
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop,
      volume.real {t ∈ Icc T (T+H T) |
        (Real.log T)^(3-δ) ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2} ≤
      2*H T*(Real.log T)^(δ-2) :=
  eventually_zeta_fourth_moment_above_log_power_measure_le_inverse_log δ hH (tendsto_inverse_log_window_of_sqrt hH hLength)

/-- Specialization to the square-root logarithmic window. -/
theorem eventually_exists_zeta_critical_sq_ge_log_cube {H : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hcq : c < 1/(2*Real.pi^2))
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hLength : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-(1/2 : ℝ))) atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop, ∃ t ∈ Icc T (T+H T),
      c*(Real.log T)^3 ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2 :=
  eventually_exists_zeta_critical_sq_ge_log_cube_inverse_log hc hcq hH (tendsto_inverse_log_window_of_sqrt hH hLength)

end Legendre.Zeta
