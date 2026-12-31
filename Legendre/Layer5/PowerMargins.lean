/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer5.UniformError
public import Legendre.Layer4.HuxleyWindowBlockEpsilon

/-! # Absorbing the contour and prime-power errors into a power margin -/
@[expose] public section
namespace Legendre.Zeta
open Filter

theorem eventually_interval_log_loss {p q K : ℝ} (hpq : p < q) (hk : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K*x^p*(1+Real.log (4*x))^2 ≤ x^q/16 := by
  let d := (q-p)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨C,hC,h⟩ := Density.Moment.exists_one_add_log_pow_le_rpow 2 d hd
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hd).eventually_ge_atTop (16*K*C*4^d)] with x hx hb
  have hx' : 0 < x := by linarith
  have hl := h (4*x) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx'.le] at hl
  calc
    _ ≤ K*x^p*(C*(4^d*x^d)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (16*K*C*4^d) * (x^p*x^d) / 16 := by ring
    _ ≤ x^d * (x^p*x^d) / 16 := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx', ← Real.rpow_add hx', show d+(p+d) = q by unfold d; ring]

theorem eventually_interval_contour_small {σ a θ C : ℝ} (hs : 1 < σ) (hu : σ ≤ 2)
    (hc : 0 < C) (hgap : σ-a < θ) :
    ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 7 ≤ x^a → x^a ≤ T → x^a+6 ≤ 4*x →
      ∀ m : ℕ, T ≤ m → (m : ℝ) ≤ 2*x →
        intervalPerronError C (x^a) T σ m ≤ x^θ/16 := by
  obtain ⟨D,hd,hb⟩ := intervalPerronError_uniform hs hu hc
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_interval_log_loss hgap (by positivity : 0 < D*2^σ)] with x hx h
  intro T h7 ht h4 m hm hm'
  have hh := hb (x^a) T (2*x) h7 ht (by linarith) m hm hm'
  rw [show 2*(2*x) = 4*x by ring] at hh
  refine hh.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans ?_)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
  rw [Real.rpow_sub hx] at h
  exact le_trans (le_of_eq (by ring)) h

theorem eventually_interval_prime_powers_small {θ : ℝ} (hθ : 1/2 < θ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → y ≤ 2*x →
      Real.log x / 2 + 2 * Real.sqrt y * Real.log y ≤ x^θ/16 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_interval_log_loss hθ (by norm_num : (0:ℝ) < 5)] with x hx h
  intro y hxy hy
  have hp : 0 < x := by linarith
  have hL := Real.log_nonneg (show 1 ≤ 4*x by linarith)
  have h₁ := Real.log_le_log hp (by linarith : x ≤ 4*x)
  have h₂ := Real.log_le_log (hp.trans_le hxy) (by linarith : y ≤ 4*x)
  have hs : Real.sqrt y ≤ 2*Real.sqrt x := by
    nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt (hp.le.trans hxy),Real.sqrt_nonneg x]
  have h3 := Real.one_le_sqrt.mpr hx
  rw [← Real.sqrt_eq_rpow] at h
  apply le_trans _ h
  have h4 : 2*Real.sqrt y*Real.log y ≤ 2*(2*Real.sqrt x)*Real.log (4*x) := by
    have := Real.log_nonneg (hx.trans hxy)
    gcongr
  have h5 : Real.log (4*x) ≤ (1+Real.log (4*x))^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg x),
    mul_le_mul_of_nonneg_right h3 hL]

end Legendre.Zeta
