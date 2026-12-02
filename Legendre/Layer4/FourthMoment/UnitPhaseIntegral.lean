/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.XiMellinKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace Legendre.Density

open Complex MeasureTheory Set

/-- A unit phase whose positive frequency increases has a nonstationary
integral bounded by twice the reciprocal frequency lower bound. -/
theorem norm_integral_unit_phase_le {U : ℝ → ℂ} {ν : ℝ → ℝ}
    {A B m : ℝ} (hAB : A ≤ B) (hm : 0 < m)
    (hν : ContDiff ℝ 1 ν) (hνpos : ∀ t ∈ Icc A B, m ≤ ν t)
    (hνinc : ∀ t ∈ Icc A B, 0 ≤ deriv ν t)
    (hU : ∀ t ∈ Icc A B, HasDerivAt U (I*(ν t : ℂ)*U t) t)
    (hunit : ∀ t ∈ Icc A B, ‖U t‖ = 1) :
    ‖∫ t : ℝ in A..B, U t‖ ≤ 2/m := by
  let v := fun t : ℝ => (ν t)⁻¹
  let r := fun t : ℝ => deriv ν t/(ν t)^2
  have hpos (t : ℝ) (ht : t ∈ Icc A B) : 0 < ν t := hm.trans_le (hνpos t ht)
  have hv (t : ℝ) (ht : t ∈ Icc A B) : HasDerivAt v (-r t) t := by
    have hh := (hν.differentiable (by norm_num) t).hasDerivAt.inv (hpos t ht).ne'
    simpa only [div_neg,neg_div,v,r,Pi.inv_def] using hh
  have hr : ContinuousOn r (Icc A B) := (hν.continuous_deriv (by norm_num)).continuousOn.div
    (hν.continuous.pow 2).continuousOn (fun t ht => pow_ne_zero _ (hpos t ht).ne')
  have hUcont : ContinuousOn U (Icc A B) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hW : ContinuousOn (fun t : ℝ => U t*(r t : ℂ)) (Icc A B) :=
    hUcont.mul (continuous_ofReal.comp_continuousOn hr)
  have hIU : IntervalIntegrable U volume A B := hUcont.intervalIntegrable_of_Icc hAB
  have hIW : IntervalIntegrable (fun t : ℝ => U t*(r t : ℂ)) volume A B :=
    hW.intervalIntegrable_of_Icc hAB
  have hIR : IntervalIntegrable r volume A B := hr.intervalIntegrable_of_Icc hAB
  have hdr (t : ℝ) (ht : t ∈ Icc A B) :
      HasDerivAt (fun t : ℝ => U t*(v t : ℂ)) (I*U t-U t*(r t : ℂ)) t := by
    have h := (hU t ht).mul ((hv t ht).ofReal_comp)
    convert h using 1
    dsimp only [v]
    rw [Complex.ofReal_inv,Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero.mpr (hpos t ht).ne']
    ring
  have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hdr t (by simpa only [uIcc_of_le hAB] using ht))
    ((hIU.const_mul I).sub hIW)
  have hIBP : I*(∫ t : ℝ in A..B, U t) =
      U B*(v B : ℂ)-U A*(v A : ℂ)+(∫ t : ℝ in A..B, U t*(r t : ℂ)) := by
    rw [intervalIntegral.integral_sub (hIU.const_mul I) hIW,intervalIntegral.integral_const_mul] at hraw
    exact sub_eq_iff_eq_add.mp hraw
  have hrnon (t : ℝ) (ht : t ∈ Icc A B) : 0 ≤ r t := div_nonneg (hνinc t ht) (sq_nonneg _)
  have hrval : (∫ t : ℝ in A..B, r t) = v A-v B := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hv t (by simpa only [uIcc_of_le hAB] using ht)) hIR.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hnormr : ‖∫ t : ℝ in A..B, U t*(r t : ℂ)‖ ≤ v A-v B := by
    rw [← hrval]
    refine (intervalIntegral.norm_integral_le_integral_norm hAB).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hAB] at ht
    change ‖U t*(r t : ℂ)‖ = r t
    rw [norm_mul,hunit t ht,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hrnon t ht),one_mul]
  have hA : v A ≤ m⁻¹ := inv_le_inv₀ (hpos A ⟨le_rfl,hAB⟩) hm |>.2 (hνpos A ⟨le_rfl,hAB⟩)
  have hn (t : ℝ) (ht : t ∈ Icc A B) : ‖U t*(v t : ℂ)‖ = v t := by
    rw [norm_mul,hunit t ht,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (hpos t ht).le)]
  have he : ‖I*(∫ t : ℝ in A..B, U t)‖ = ‖∫ t : ℝ in A..B, U t‖ := by rw [norm_mul,norm_I,one_mul]
  rw [← he,hIBP]
  calc
    _ ≤ ‖U B*(v B : ℂ)-U A*(v A : ℂ)‖+
        ‖∫ t : ℝ in A..B, U t*(r t : ℂ)‖ := norm_add_le _ _
    _ ≤ (v B+v A)+(v A-v B) := by
      refine add_le_add ((norm_sub_le _ _).trans_eq ?_) hnormr
      rw [hn B ⟨hAB,le_rfl⟩,hn A ⟨le_rfl,hAB⟩]
    _ ≤ _ := by
      have hmp : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
      rw [div_eq_mul_inv]
      linarith only [hA,hmp]

end Legendre.Density
