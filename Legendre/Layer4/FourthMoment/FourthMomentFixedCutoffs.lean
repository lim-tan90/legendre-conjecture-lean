/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.FourthMomentCutoffs

@[expose] public section
namespace Legendre.Zeta

open Set

/-- A sufficiently small fixed proportion of the height has a positive
reflection slope and keeps both logarithmic cutoffs within bounded distance. -/
theorem exists_fourthMoment_rectangle_cutoffs :
    ∃ a D T₀ : ℝ, 0 < a ∧ 0 < D ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      let M := ⌊a*T⌋₊
      let N := fourthMomentContourCutoff T
      1 ≤ M ∧ (M : ℝ) ≤ T ∧ 1 ≤ Real.log N ∧ 10*T ≤ (N : ℝ) ∧ (N : ℝ) ≤ 16*T ∧
      |Real.log M-Real.log T| ≤ D ∧ |Real.log N-Real.log T| ≤ D ∧
      ∀ t ∈ Icc (T/2) T, 1+Real.log N+Real.log M ≤ xiCriticalFrequency t := by
  let K := 59+|Real.eulerMascheroniConstant|+Real.log Real.pi
  let A := 2*(K+Real.log 4)+Real.log 16+1
  let a := Real.exp (-A)
  let D := 1+max |Real.log (a/2)| (Real.log 16)
  let T₀ := max (4/a) (Real.exp 1)
  have hK : 0 ≤ K := by
    dsimp only [K]
    have hPi := Real.log_nonneg (show 1 ≤ Real.pi by linarith only [Real.pi_gt_three])
    positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have ha : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := by dsimp only [a]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hT₀ : 2 ≤ T₀ := by
    apply (le_max_left _ _).trans' _
    apply (le_div_iff₀ ha).2
    linarith only [ha₁]
  have hD : 0 < D := by
    dsimp [D]
    have h := (abs_nonneg (Real.log (a/2))).trans (le_max_left _ (Real.log 16))
    linarith only [h]
  refine ⟨a,D,T₀,ha,hD,hT₀,?_⟩
  intro T hT
  let M := ⌊a*T⌋₊
  let N := fourthMomentContourCutoff T
  have hT₂ := hT₀.trans hT
  have hTpos : 0 < T := by linarith only [hT₂]
  have hprod : 4 ≤ a*T := by
    have h := (div_le_iff₀ ha).1 ((le_max_left (4/a) (Real.exp 1)).trans hT)
    simpa only [mul_comm a T] using h
  have hMlo : a*T/2 ≤ (M : ℝ) := by
    have h := Nat.lt_floor_add_one (a*T)
    dsimp only [M]
    linarith only [hprod,h]
  have hMhi : (M : ℝ) ≤ a*T := Nat.floor_le (mul_nonneg ha.le hTpos.le)
  have hMT : (M : ℝ) ≤ T := hMhi.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁ hTpos.le)
  have hM₁ : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ M by linarith only [hprod,hMlo])
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM₁
  have hNlo : 10*T ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ 16*T :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*T)).le.trans (by linarith only [hT₂])
  have hTN : T ≤ (N : ℝ) := by linarith only [hNlo,hTpos]
  have hNlog : 1 ≤ Real.log N := by
    have hE : Real.exp 1 ≤ T := (le_max_right (4/a) (Real.exp 1)).trans hT
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hE.trans hTN)
  have hML := Real.log_le_log (div_pos (mul_pos ha hTpos) (by norm_num)) hMlo
  rw [show a*T/2 = (a/2)*T by ring,Real.log_mul (by positivity : a/2 ≠ 0) hTpos.ne'] at hML
  have hMH := Real.log_le_log hMp hMhi
  rw [Real.log_mul ha.ne' hTpos.ne',show Real.log a = -A by simp [a]] at hMH
  have hMb : |Real.log M-Real.log T| ≤ D := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hMp hMT))]
    have hm := (neg_le_abs (Real.log (a/2))).trans (le_max_left _ (Real.log 16))
    dsimp only [D]
    linarith only [hm,hML]
  have hNb : |Real.log N-Real.log T| ≤ D := by
    have hh := Real.log_le_log (hTpos.trans_le hTN) hNhi
    rw [Real.log_mul (by norm_num) hTpos.ne'] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hTpos hTN))]
    have hm := le_max_right |Real.log (a/2)| (Real.log 16)
    dsimp only [D]
    linarith only [hm,hh]
  refine ⟨hM₁,hMT,hNlog,hNlo,hNhi,hMb,hNb,?_⟩
  intro t ht
  have ht₀ : 0 ≤ t := by linarith only [ht.1,hTpos]
  have h := xiCriticalFrequency_lower t ht₀
  have hheight := Real.log_le_log (show 0 < T/4 by positivity)
    (show T/4 ≤ t/2+2 by linarith only [ht.1])
  rw [Real.log_div hTpos.ne' (by norm_num : (4 : ℝ) ≠ 0)] at hheight
  change 2*Real.log (t/2+2)-2*K ≤ xiCriticalFrequency t at h
  dsimp only [A] at hMH
  have hNH := Real.log_le_log (hTpos.trans_le hTN) hNhi
  rw [Real.log_mul (by norm_num) hTpos.ne'] at hNH
  linarith only [h,hheight,hMH,hNH]

/-- A sufficiently small fixed proportion of the height has a positive
reflection slope and keeps both logarithmic cutoffs within bounded distance. -/
theorem exists_fourthMoment_fixed_cutoffs :
    ∃ a D T₀ : ℝ, 0 < a ∧ 0 < D ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      let M := ⌊a*T⌋₊
      let N := fourthMomentContourCutoff T
      1 ≤ M ∧ (M : ℝ) ≤ T ∧ 1 ≤ Real.log N ∧ 10*T ≤ (N : ℝ) ∧ (N : ℝ) ≤ 16*T ∧
      |Real.log M-Real.log T| ≤ D ∧ |Real.log N-Real.log T| ≤ D ∧
      ∀ t ∈ Icc (T/2) T, 1+2*Real.log M ≤ xiCriticalFrequency t := by
  obtain ⟨a,D,T₀,ha,hD,hT₀,h⟩ := exists_fourthMoment_rectangle_cutoffs
  refine ⟨a,D,T₀,ha,hD,hT₀,?_⟩
  intro T hT
  obtain ⟨hm,hmt,hl,hlo,hhi,hd,he,hgap⟩ := h T hT
  refine ⟨hm,hmt,hl,hlo,hhi,hd,he,?_⟩
  intro t ht
  have hp : (0 : ℝ) < ⌊a*T⌋₊ := by exact_mod_cast hm
  have hmn := Real.log_le_log hp (hmt.trans (show T ≤ (fourthMomentContourCutoff T : ℝ) by
    linarith only [hT₀,hT,hlo]))
  linarith only [hgap t ht,hmn]

end Legendre.Zeta
