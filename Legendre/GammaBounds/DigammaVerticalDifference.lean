/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.GammaBounds.DigammaTailEstimate

@[expose] public section
namespace Legendre.Density.GammaBounds

open Complex

/-- Subtracting the two absolutely convergent digamma series gives a
product of two resolvents at each nonnegative integer. -/
theorem hasSum_digamma_sub {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    HasSum (fun n : ℕ => (z-w)/((z+n)*(w+n))) (Complex.digamma z-Complex.digamma w) := by
  have h := (density_digamma_hasSum z hz).sub (density_digamma_hasSum w hw)
  rw [add_sub_add_right_eq_sub] at h
  have he (n : ℕ) :
      (z-w)/((z+n)*(w+n)) = densityDigammaTerm z n-densityDigammaTerm w n := by
    have hn (v : ℂ) (hv : 0 < v.re) : v+n ≠ 0 := by
      intro hz₀
      have hvn : 0 < (v+n).re := by simp only [add_re,natCast_re]; positivity
      simp [hz₀] at hvn
    dsimp only [densityDigammaTerm]
    rw [sub_sub_sub_cancel_left]
    field_simp [hn z hz,hn w hw]
    ring
  simpa only [he] using h

/-- Two points in the right half-plane at imaginary heights at least `Y`
have a digamma difference of order their separation divided by `1+Y`. -/
theorem norm_digamma_sub_le_div_height {z w : ℂ} {Y : ℝ} (hY : 0 ≤ Y)
    (hz : 1/8 ≤ z.re) (hw : 1/8 ≤ w.re) (hzi : Y ≤ |z.im|) (hwi : Y ≤ |w.im|) :
    ‖Complex.digamma z-Complex.digamma w‖ ≤ 226*‖z-w‖/(Y+1) := by
  let N := ⌈Y⌉₊+1
  let f := fun n : ℕ => (z-w)/((z+n)*(w+n))
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNY : Y+1 ≤ (N : ℝ) := by
    dsimp [N]
    exact_mod_cast add_le_add_left (Nat.le_ceil Y) 1
  have hNhi : (N : ℝ) ≤ 2*(Y+1) := by
    have h := Nat.ceil_lt_add_one hY
    dsimp [N]
    push_cast
    linarith
  have hp : 0 < Y+1 := by positivity
  have hsum : HasSum f (Complex.digamma z-Complex.digamma w) :=
    hasSum_digamma_sub (by linarith only [hz]) (by linarith only [hw])
  have hn (v : ℂ) (hv : 1/8 ≤ v.re) (hi : Y ≤ |v.im|) (n : ℕ) :
      (Y+1)/9 ≤ ‖v+n‖ := by
    have hr := re_le_norm (v+n)
    have him := abs_im_le_norm (v+n)
    simp only [add_re,add_im,natCast_re,natCast_im,add_zero] at hr him
    linarith only [hr,him,hi,hv,Nat.cast_nonneg (α := ℝ) n]
  have hnt (v : ℂ) (hv : 1/8 ≤ v.re) (n : ℕ) : ((n : ℝ)+1)/8 ≤ ‖v+n‖ := by
    have hr := re_le_norm (v+n)
    simp only [add_re,natCast_re] at hr
    linarith only [hr,hv,Nat.cast_nonneg (α := ℝ) n]
  have hhead (n : ℕ) : ‖f n‖ ≤ (81*‖z-w‖)/(Y+1)^2 := by
    rw [show ‖f n‖ = ‖z-w‖/(‖z+n‖*‖w+n‖) by simp [f]]
    have hprod := mul_le_mul (hn z hz hzi n) (hn w hw hwi n) (by positivity) (norm_nonneg _)
    calc
      _ ≤ ‖z-w‖/(((Y+1)/9)*((Y+1)/9)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod
      _ = _ := by field_simp [hp.ne']; ring
  have htail (n : ℕ) : ‖f n‖ ≤ (64*‖z-w‖)*(1/((n : ℝ)+1)^2) := by
    rw [show ‖f n‖ = ‖z-w‖/(‖z+n‖*‖w+n‖) by simp [f]]
    have hprod := mul_le_mul (hnt z hz n) (hnt w hw n) (by positivity) (norm_nonneg _)
    calc
      _ ≤ ‖z-w‖/((((n : ℝ)+1)/8)*(((n : ℝ)+1)/8)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod
      _ = _ := by
        field_simp [show (n : ℝ)+1 ≠ 0 by positivity]
        ring
  have hHd : (∑ n ∈ Finset.range N, ‖f n‖) ≤ 162*‖z-w‖/(Y+1) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (81*‖z-w‖)/(Y+1)^2 :=
        Finset.sum_le_sum fun n _ => hhead n
      _ = (N : ℝ)*((81*‖z-w‖)/(Y+1)^2) := by simp [nsmul_eq_mul]
      _ ≤ (2*(Y+1))*((81*‖z-w‖)/(Y+1)^2) :=
        mul_le_mul_of_nonneg_right hNhi (by positivity)
      _ = _ := by field_simp; ring
  have hnorm := (summable_nat_add_iff N).mpr hsum.summable.norm
  have hmajor := (summable_nat_add_iff N).mpr Complex.summable_one_div_natCast_add_one_sq
  have hTl : (∑' n : ℕ, ‖f (n+N)‖) ≤ 64*‖z-w‖/(Y+1) := by
    calc
      _ ≤ ∑' n : ℕ, (64*‖z-w‖)*(1/(((n+N : ℕ) : ℝ)+1)^2) :=
        hnorm.tsum_le_tsum (fun n => htail (n+N)) (hmajor.mul_left _)
      _ = (64*‖z-w‖)*(∑' n : ℕ, 1/(((n+N : ℕ) : ℝ)+1)^2) := tsum_mul_left
      _ ≤ (64*‖z-w‖)*(N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (Complex.tsum_one_div_natCast_add_add_one_sq_le hN) (by positivity)
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) hp hNY
  calc
    _ = ‖∑' n : ℕ, f n‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖f n‖ := norm_tsum_le_tsum_norm hsum.summable.norm
    _ = (∑ n ∈ Finset.range N, ‖f n‖)+(∑' n : ℕ, ‖f (n+N)‖) :=
      (hsum.summable.norm.sum_add_tsum_nat_add N).symm
    _ ≤ (162*‖z-w‖)/(Y+1)+(64*‖z-w‖)/(Y+1) := add_le_add hHd hTl
    _ = _ := by ring

end Legendre.Density.GammaBounds
