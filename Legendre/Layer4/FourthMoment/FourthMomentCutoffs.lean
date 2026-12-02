/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalPhaseDerivative
public import Legendre.Layer4.FourthMoment.DivisorSquareAsymptotic

@[expose] public section
namespace Legendre.Zeta

open Filter Set
open scoped Topology

/-- The short Dirichlet length is smaller than the height by one logarithm. -/
noncomputable def fourthMomentShortCutoff (T : ℝ) : ℕ := ⌊T/Real.log T⌋₊

/-- The whole contour is split at a height-comparable integer cutoff. -/
noncomputable def fourthMomentContourCutoff (T : ℝ) : ℕ := ⌈10*T⌉₊

private theorem tendsto_real_div_log_atTop :
    Tendsto (fun T : ℝ => T/Real.log T) atTop atTop := by
  have h : Tendsto (fun T : ℝ => Real.log T/T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hp : ∀ᶠ T : ℝ in atTop, Real.log T/T ∈ Ioi (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h,hp⟩)
  simpa only [Function.comp_def,inv_div] using ht

theorem fourthMomentShortCutoff_tendsto :
    Tendsto fourthMomentShortCutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp tendsto_real_div_log_atTop

theorem fourthMomentContourCutoff_tendsto :
    Tendsto fourthMomentContourCutoff atTop atTop := by
  exact tendsto_nat_ceil_atTop.comp (tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 10)
    tendsto_id)

theorem fourthMomentShortCutoff_relative :
    Tendsto (fun T : ℝ => (fourthMomentShortCutoff T : ℝ)/T) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_nonneg (Nat.cast_nonneg _) (zero_lt_one.trans hT).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT₀ := zero_lt_one.trans hT
    have hlog := Real.log_pos hT
    apply (div_le_div_of_nonneg_right (Nat.floor_le (div_nonneg hT₀.le hlog.le)) hT₀.le).trans_eq
    field_simp [hT₀.ne',hlog.ne']

private theorem tendsto_log_rescaled_cutoff {f g : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun T => f T/g T) atTop (𝓝 c))
    (hp : ∀ᶠ T in atTop, 0 < f T ∧ 0 < g T)
    (hg : Tendsto (fun T => Real.log (g T)/Real.log T) atTop (𝓝 1)) :
    Tendsto (fun T => Real.log (f T)/Real.log T) atTop (𝓝 1) := by
  have hlog := (Real.continuousAt_log hc).tendsto.comp h
  have hz := hlog.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  simp only [mul_zero] at hz
  have hl := hg.add hz
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [hp] with T hT
  dsimp only [Function.comp_apply]
  rw [Real.log_div hT.1.ne' hT.2.ne',← div_eq_mul_inv,sub_div]
  ring

theorem fourthMomentShortCutoff_log_ratio :
    Tendsto (fun T : ℝ => Real.log (fourthMomentShortCutoff T)/Real.log T) atTop (𝓝 1) := by
  have hl : Tendsto (fun T : ℝ => Real.log (T/Real.log T)/Real.log T) atTop (𝓝 1) := by
    have h : Tendsto (fun T : ℝ => Real.log T/T) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hz := h.comp Real.tendsto_log_atTop
    have he := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    rw [sub_zero] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hp := Real.log_pos hT
    dsimp only [Function.comp_apply]
    rw [Real.log_div (zero_lt_one.trans hT).ne' hp.ne',sub_div,div_self hp.ne']
  apply tendsto_log_rescaled_cutoff (by norm_num : (1 : ℝ) ≠ 0)
    (tendsto_nat_floor_div_atTop.comp tendsto_real_div_log_atTop) _ hl
  filter_upwards [fourthMomentShortCutoff_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with T hM hT
  exact ⟨by exact_mod_cast (show 0 < fourthMomentShortCutoff T from hM),
    div_pos (zero_lt_one.trans hT) (Real.log_pos hT)⟩

theorem fourthMomentContourCutoff_log_ratio :
    Tendsto (fun T : ℝ => Real.log (fourthMomentContourCutoff T)/Real.log T) atTop (𝓝 1) := by
  have h10 : Tendsto (fun T : ℝ => 10*T) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 10) tendsto_id
  have hl : Tendsto (fun T : ℝ => Real.log (10*T)/Real.log T) atTop (𝓝 1) := by
    have hz : Tendsto (fun T : ℝ => (Real.log 10)*(Real.log T)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_apply] using
        (tendsto_const_nhds (x := Real.log 10)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    have he := hz.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hp := Real.log_pos hT
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hT).ne',add_div,div_self hp.ne',div_eq_mul_inv]
  apply tendsto_log_rescaled_cutoff (by norm_num : (1 : ℝ) ≠ 0)
    (tendsto_nat_ceil_div_atTop.comp h10) _ hl
  filter_upwards [fourthMomentContourCutoff_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with T hN hT
  exact ⟨by exact_mod_cast (show 0 < fourthMomentContourCutoff T from hN),by linarith only [hT]⟩

/-- For sufficiently high shells, the cutoff hypotheses and the frequency
gap for the reflected product hold simultaneously. -/
theorem fourthMomentCutoffs_eventually :
    ∀ᶠ T : ℝ in atTop,
      2 ≤ T ∧ 1 ≤ fourthMomentShortCutoff T ∧ (fourthMomentShortCutoff T : ℝ) ≤ T ∧
      1 ≤ Real.log (fourthMomentContourCutoff T) ∧
      10*T ≤ (fourthMomentContourCutoff T : ℝ) ∧ (fourthMomentContourCutoff T : ℝ) ≤ 16*T ∧
      ∀ t ∈ Icc (T/2) T, 1+2*Real.log (fourthMomentShortCutoff T) ≤ xiCriticalFrequency t := by
  let K := 59+|Real.eulerMascheroniConstant|+Real.log Real.pi
  have he : ∀ᶠ T : ℝ in atTop, (1/2 : ℝ)+K+Real.log 4 ≤ Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop _
  have hN := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      fourthMomentContourCutoff_tendsto)).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    fourthMomentShortCutoff_tendsto.eventually_ge_atTop 1,hN,he] with T hT hlog hM hNlog hloglog
  have hT₀ : 0 < T := by linarith only [hT]
  have hlog₀ : 0 < Real.log T := zero_lt_one.trans_le hlog
  have hY : 0 < T/Real.log T := div_pos hT₀ hlog₀
  have hshort : (fourthMomentShortCutoff T : ℝ) ≤ T/Real.log T := Nat.floor_le hY.le
  have hNlo : 10*T ≤ (fourthMomentContourCutoff T : ℝ) := Nat.le_ceil _
  have hNhi : (fourthMomentContourCutoff T : ℝ) ≤ 16*T :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*T)).le.trans (by linarith only [hT])
  refine ⟨hT,hM,hshort.trans (div_le_self hT₀.le hlog),hNlog,hNlo,hNhi,?_⟩
  intro t ht
  have hMpos : (0 : ℝ) < fourthMomentShortCutoff T := by exact_mod_cast (show 0 < fourthMomentShortCutoff T from hM)
  have hShortLog := Real.log_le_log hMpos hshort
  rw [Real.log_div hT₀.ne' hlog₀.ne'] at hShortLog
  have ht₀ : 0 ≤ t := by linarith only [hT,ht.1]
  have hheight := Real.log_le_log (show 0 < T/4 by positivity)
    (show T/4 ≤ t/2+2 by linarith only [ht.1])
  rw [Real.log_div hT₀.ne' (by norm_num : (4 : ℝ) ≠ 0)] at hheight
  have hphase := xiCriticalFrequency_lower t ht₀
  change (1/2 : ℝ)+K+Real.log 4 ≤ Real.log (Real.log T) at hloglog
  change 2*Real.log (t/2+2)-2*K ≤ xiCriticalFrequency t at hphase
  linarith only [hShortLog,hheight,hphase,hloglog]

end Legendre.Zeta
