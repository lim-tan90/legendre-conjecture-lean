/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.GuthMaynard.CentralDensity
public import Legendre.Layer4.HuxleyDensity

/-! # A density estimate with no fixed power loss at the right edge -/
@[expose] public section
namespace Legendre.Zeta
open Set Density.Moment

theorem ingham_or_guth_exponent_le (σ : ℝ) (hσ : σ ∈ Icc (1/2 : ℝ) 1) :
    3*(1-σ)/(2-σ) ≤ 30/13*(1-σ) ∨ 15*(1-σ)/(3+5*σ) ≤ 30/13*(1-σ) := by
  have hn : 0 ≤ 1-σ := by linarith [hσ.2]
  rcases le_total σ (7/10) with h | h
  · left
    rw [div_le_iff₀ (by linarith : 0 < 2-σ)]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr h)]
  · right
    rw [div_le_iff₀ (by linarith : 0 < 3+5*σ)]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr h)]

/-- On the last tenth of the strip the book exponent is already small
enough, and its loss is a fixed logarithm rather than a power of T. -/
theorem huxley_book_exponent_right_edge {σ : ℝ} (hs : 9/10 ≤ σ) (hu : σ ≤ 1) :
    huxleyBookExponent σ ≤ 30/13*(1-σ) := by
  have hd : 0 < σ^2+σ-1 := by nlinarith
  have h : (5*σ-3)/(σ^2+σ-1) ≤ 30/13 := by
    rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg (σ-9/10)]
  unfold huxleyBookExponent
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu)

/-- Away from one, the loss T^ε can be paid from (b-30/13)(1-σ).
The constant may depend on b and is uniform in σ and T. -/
theorem hybrid_density_log_bound {b : ℝ} (hb : 30/13 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1/2 : ℝ) 1, ∀ T : ℝ, 2 ≤ T →
      (zeroDensityCount σ T : ℝ) ≤ C*T^(b*(1-σ))*(1+Real.log T)^38 := by
  let ε := (b-30/13)/10
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨I,hi,hi'⟩ := ingham_density_epsilon ε he
  obtain ⟨G,hg,hg'⟩ := guth_maynard_density_epsilon ε he
  obtain ⟨H,hh,hh'⟩ := huxley_book_density_log_bound
  refine ⟨I+G+H,by positivity,fun σ hσ T hT => ?_⟩
  have ht : 1 ≤ T := by linarith
  have htp : 0 < T := by linarith
  have hL := Real.log_nonneg ht
  have hl : 1 ≤ (1+Real.log T)^38 := one_le_pow₀ (by linarith)
  by_cases hs : 9/10 ≤ σ
  · have hpow := (huxley_book_exponent_right_edge hs hσ.2).trans
      (mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr hσ.2))
    refine (hh' σ ⟨by linarith,hσ.2⟩ T hT).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le ht hpow) (by positivity) (by positivity)) (by positivity)
  have hgap : 30/13*(1-σ)+ε ≤ b*(1-σ) := by
    unfold ε
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (by linarith : 0 ≤ 9/10-σ)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hl)
  rcases ingham_or_guth_exponent_le σ hσ with h | h
  · exact (hi' σ hσ T hT).trans (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity) (by positivity))
  · exact (hg' σ hσ T hT).trans (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity) (by positivity))

end Legendre.Zeta
