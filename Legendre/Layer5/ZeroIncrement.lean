/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.PerronFullExplicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Short-interval increments in the explicit formula

Differentiating before taking absolute values cancels the denominator ρ.
The bound scales with the interval length, including for low zeros.
-/
@[expose] public section
namespace Legendre.Zeta

open Complex Set

/-- The absolute zero contribution per unit interval length, with both signs
of the ordinate and the same multiplicities as in the explicit formula. -/
noncomputable def intervalZeroMass (x T : ℝ) : ℝ :=
  ∑ ρ ∈ (symmetricZeros_finite T).toFinset,
    (zeroMultiplicity ρ : ℝ) * x ^ (ρ.re - 1)

theorem norm_perronWeight_increment_le {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ‖perronWeight (x+h) ρ - perronWeight x ρ‖ ≤ x ^ (ρ.re - 1) * h := by
  have hn : ρ ≠ 0 := by
    intro he
    exact hρ.2.1.ne' (by rw [he, zero_re])
  have hd (t : ℝ) (ht : t ∈ Icc x (x+h)) :
      HasDerivWithinAt (fun u => perronWeight u ρ) ((t : ℂ) ^ (ρ-1)) (Icc x (x+h)) t := by
    have d := (hasDerivAt_ofReal_cpow_const (hx.trans_le ht.1).ne' hn).div_const ρ
    rw [mul_div_cancel_left₀ _ hn] at d
    exact d.hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Icc x (x+h)) :
      ‖(t : ℂ) ^ (ρ-1)‖ ≤ x ^ (ρ.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le ht.1), sub_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos hx ht.1 (sub_nonpos.mpr hρ.2.2.le)
  have hxy := le_add_of_nonneg_right (a := x) hh
  simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] using
    (convex_Icc x (x+h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)

theorem norm_truncatedZeroSum_increment_le {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (T : ℝ) :
    ‖truncatedZeroSum (x+h) T - truncatedZeroSum x T‖ ≤ intervalZeroMass x T * h := by
  unfold truncatedZeroSum intervalZeroMass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_perronWeight_increment_le hx hh ((symmetricZeros_finite T).mem_toFinset.mp hρ).1)
    (Nat.cast_nonneg _)

end Legendre.Zeta
