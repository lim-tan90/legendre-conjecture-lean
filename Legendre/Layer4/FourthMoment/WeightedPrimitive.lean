/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace Legendre.Density

open MeasureTheory Set
open scoped Topology

/-- A uniform bound on the primitive controls integration against a
continuously differentiable weight by its endpoint and total variation. -/
theorem norm_integral_mul_le_of_bounded_primitive
    {𝕂 : Type*} [RCLike 𝕂] {g w : ℝ → 𝕂} {A B K : ℝ} (hAB : A ≤ B)
    (hg : Continuous g) (hw : ContDiff ℝ 1 w)
    (h : ∀ x ∈ Icc A B, ‖∫ t in A..x, g t‖ ≤ K) :
    ‖∫ t in A..B, w t*g t‖ ≤ K*(‖w B‖+(∫ t in A..B, ‖deriv w t‖)) := by
  let P : ℝ → 𝕂 := fun x => ∫ t in A..x, g t
  have hP (x : ℝ) : HasDerivAt P (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable A x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 (fun x => (hP x).continuousAt)
  have hw' := hw.continuous_deriv (by norm_num)
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := w) (v := P) hw.continuous.continuousOn hPc.continuousOn
    (fun x _ => (hw.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => hP x) (hw'.intervalIntegrable A B) (hg.intervalIntegrable A B)
  have hzero : P A = 0 := intervalIntegral.integral_same
  rw [hIBP,hzero,mul_zero,sub_zero]
  have hEnd : ‖w B*P B‖ ≤ K*‖w B‖ := by
    rw [norm_mul,mul_comm ‖w B‖]
    exact mul_le_mul_of_nonneg_right (h B ⟨hAB,le_rfl⟩) (norm_nonneg _)
  have hMid : ‖∫ t in A..B, deriv w t*P t‖ ≤ K*(∫ t in A..B, ‖deriv w t‖) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hAB).trans ?_
    apply intervalIntegral.integral_mono_on hAB ((hw'.mul hPc).norm.intervalIntegrable A B)
      ((continuous_const.mul hw'.norm).intervalIntegrable A B)
    intro t ht
    change ‖deriv w t*P t‖ ≤ K*‖deriv w t‖
    rw [norm_mul,mul_comm ‖deriv w t‖]
    exact mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add hEnd hMid).trans_eq (by ring))

/-- The real form of the endpoint and total-variation estimate. -/
theorem abs_integral_mul_le_of_bounded_primitive
    {g w : ℝ → ℝ} {A B K : ℝ} (hAB : A ≤ B)
    (hg : Continuous g) (hw : ContDiff ℝ 1 w)
    (h : ∀ x ∈ Icc A B, |∫ t in A..x, g t| ≤ K) :
    |∫ t in A..B, w t*g t| ≤ K*(|w B|+(∫ t in A..B, |deriv w t|)) := by
  simpa only [Real.norm_eq_abs] using norm_integral_mul_le_of_bounded_primitive hAB hg hw
    (by simpa only [Real.norm_eq_abs] using h)

end Legendre.Density
