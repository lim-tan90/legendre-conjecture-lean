/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.ZetaSecondMoment
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace Legendre.Density.Moment

open MeasureTheory Set

/-- A normalized mean-square error controls the difference of the two
normalized square integrals on a compact interval. -/
theorem abs_div_integral_norm_sq_sub_le_of_mean {A B K : ℝ} (hK : 0 < K)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    let E := (∫ t in Icc A B, ‖f t-g t‖^2)/K
    let Q := (∫ t in Icc A B, ‖g t‖^2)/K
    |(∫ t in Icc A B, ‖f t‖^2)/K-(∫ t in Icc A B, ‖g t‖^2)/K| ≤
      2*√E*√Q+E := by
  dsimp only
  let μ := volume.restrict (Icc A B)
  let u := fun t : ℝ => ‖f t-g t‖
  let v := fun t : ℝ => ‖g t‖
  let E := ∫ t, u t^2 ∂μ
  let Q := ∫ t, v t^2 ∂μ
  have hu : Continuous u := (hf.sub hg).norm
  have hv : Continuous v := hg.norm
  have hnE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hnQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have huI : Integrable (fun t => u t^2) μ := (hu.pow 2).continuousOn.integrableOn_Icc
  have hvI : Integrable (fun t => v t^2) μ := (hv.pow 2).continuousOn.integrableOn_Icc
  have hF : Integrable (fun t => ‖f t‖^2) μ := (hf.norm.pow 2).continuousOn.integrableOn_Icc
  have huvI : Integrable (fun t => u t*v t) μ := (hu.mul hv).continuousOn.integrableOn_Icc
  have hu₂ : MemLp u 2 μ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 huI
  have hv₂ : MemLp v 2 μ := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).2 hvI
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : Real.HolderConjugate 2 2)
    (Filter.Eventually.of_forall fun t => show 0 ≤ u t from norm_nonneg _)
    (Filter.Eventually.of_forall fun t => show 0 ≤ v t from norm_nonneg _)
    (by simpa using hu₂ : MemLp u (ENNReal.ofReal 2) μ)
    (by simpa using hv₂ : MemLp v (ENNReal.ofReal 2) μ)
  change (∫ t, u t*v t ∂μ) ≤
    (∫ t, u t^(2:ℝ) ∂μ)^(1/2:ℝ)*(∫ t, v t^(2:ℝ) ∂μ)^(1/2:ℝ) at hCS
  simp only [← Real.sqrt_eq_rpow,Real.rpow_two] at hCS
  have hpoint (t : ℝ) : |‖f t‖^2-‖g t‖^2| ≤ 2*(u t*v t)+u t^2 := by
    have h := abs_norm_sub_norm_le (f t) (g t)
    have htri : ‖f t‖+‖g t‖ ≤ 2*v t+u t := by
      dsimp only [u,v]
      linarith only [(abs_le.mp h).2]
    calc
      _ = |‖f t‖-‖g t‖| *(‖f t‖+‖g t‖) := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ ‖f t‖+‖g t‖),← abs_mul]
        congr 1
        ring
      _ ≤ u t*(2*v t+u t) := mul_le_mul h htri (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have hInt : |(∫ t, ‖f t‖^2 ∂μ)-Q| ≤ 2*√E*√Q+E := by
    change |(∫ t, ‖f t‖^2 ∂μ)-(∫ t, v t^2 ∂μ)| ≤ _
    rw [← integral_sub hF hvI]
    apply abs_integral_le_integral_abs.trans
    have hM := integral_mono (hF.sub hvI).abs ((huvI.const_mul 2).add huI) hpoint
    apply hM.trans
    have he : (∫ t, 2*(u t*v t)+u t^2 ∂μ) = 2*(∫ t, u t*v t ∂μ)+E := by
      rw [integral_add (huvI.const_mul 2 : Integrable (fun t => 2*(u t*v t)) μ) huI,integral_const_mul]
    change (∫ t, 2*(u t*v t)+u t^2 ∂μ) ≤ _
    rw [he]
    have h := mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2)
    change 2*(∫ t, u t*v t ∂μ) ≤ 2*(√E*√Q) at h
    linarith only [h]
  change |(∫ t, ‖f t‖^2 ∂μ)/K-Q/K| ≤ 2*√(E/K)*√(Q/K)+E/K
  rw [← sub_div,abs_div,abs_of_pos hK]
  apply (div_le_div_of_nonneg_right hInt hK.le).trans_eq
  rw [Real.sqrt_div hnE,Real.sqrt_div hnQ,add_div]
  congr 1
  calc
    (2*√E*√Q)/K = (2*√E*√Q)/(√K*√K) := by rw [Real.mul_self_sqrt hK.le]
    _ = 2*(√E/√K)*(√Q/√K) := by ring

end Legendre.Density.Moment
