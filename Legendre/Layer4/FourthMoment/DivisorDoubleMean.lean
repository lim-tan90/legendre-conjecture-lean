/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DoubleMeanKernel

@[expose] public section
namespace Legendre.Zeta
open Density Density.Moment Real

private noncomputable def coeff := verticalCoefficients zetaSquareCoefficient (1/2)

private theorem scaled_norm (n : ℕ) (hn : 0 < n) :
    ‖coeff n‖*√(n : ℝ) = n.divisors.card := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  unfold coeff
  rw [norm_verticalCoefficients _ _ hn,zetaSquareCoefficient,Complex.norm_natCast,
    Real.rpow_neg hp.le,← Real.sqrt_eq_rpow]
  field_simp

private theorem log_pair_bound {m n N : ℕ} (hm : m ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 N) :
    ‖coeff m‖*‖coeff n‖*((log n-log m)⁻¹)^2 ≤
      2*(‖coeff m‖*‖coeff n‖) +
      2*N*((m.divisors.card : ℝ)*(n.divisors.card : ℝ)/((n : ℝ)-m)^2) := by
  have hm' := (Finset.mem_Icc.mp hm).1
  have hn' := (Finset.mem_Icc.mp hn).1
  let r := √((n : ℝ)*m)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hrN : r ≤ N := by
    apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [sq]
    exact mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
      (by exact_mod_cast (Finset.mem_Icc.mp hm).2) (by positivity) (by positivity)
  have hpair : ‖coeff m‖*‖coeff n‖*r = (m.divisors.card : ℝ)*n.divisors.card := by
    rw [← scaled_norm m hm',← scaled_norm n hn']
    unfold r
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  have he := abs_log_reciprocal_sub_scaled_linear_le
    (show (0 : ℝ) < n by exact_mod_cast hn') (show (0 : ℝ) < m by exact_mod_cast hm')
  let u := (log n-log m)⁻¹
  let v := r*((n : ℝ)-m)⁻¹
  have hs : u^2 ≤ 2+2*v^2 := by
    have hh : |u-v| ≤ 1 := he
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at h2
    nlinarith only [h2,sq_nonneg (u-2*v)]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ‖coeff m‖*‖coeff n‖)).trans
  rw [← hpair]
  have h := mul_le_mul_of_nonneg_right hrN
    (show 0 ≤ 2*(‖coeff m‖*‖coeff n‖)*r*(((n : ℝ)-m)⁻¹)^2 by positivity)
  unfold v
  simp only [div_eq_mul_inv,← inv_pow]
  linarith only [h]

/-- The twice-integrated off-diagonal error saves one logarithm at
interval lengths comparable to the polynomial length. -/
theorem xiCriticalPolynomial_double_mean_error :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (A B C D : ℝ), 1 ≤ N →
      |(∫ s in C..D, ∫ t in A..B, ‖xiCriticalPolynomial N (t+s)‖^2) -
        (D-C)*((B-A)*xiCriticalEnergy (Finset.Icc 1 N))| ≤
          K*(N : ℝ)^2*(1+log N)^2 := by
  obtain ⟨K,hK,h⟩ := pairWeight_bound
  refine ⟨32+8*K,by positivity,fun N A B C D hN => ?_⟩
  apply (abs_double_mean_sub_diagonal N coeff A B C D).trans
  have ht := Finset.sum_le_sum (s := Finset.Icc 1 N) fun m hm =>
    Finset.sum_le_sum (s := Finset.Icc 1 N) fun n hn => log_pair_bound hm hn
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at ht
  have hs := pow_le_pow_left₀
    (Finset.sum_nonneg (fun n (_ : n ∈ Finset.Icc 1 N) => norm_nonneg (coeff n)))
    (xiCriticalCoefficients_abs_mass_le N) 2
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg N)] at hs
  have he := mul_le_mul_of_nonneg_left (h N hN) (by positivity : (0 : ℝ) ≤ N)
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4)).trans
  linarith only [hs,he,show 0 ≤ (N : ℝ)*((N : ℝ)-1)*(1+log N)^2 from
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hN))) (sq_nonneg _)]

/-- The product of the two lengths suffices. In particular both lengths
can equal N, with no logarithmic enlargement of the interval. -/
theorem xiCriticalPolynomial_double_mean_two_terms :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (A H R : ℝ), 1 ≤ N → 0 ≤ H → 0 ≤ R → (N : ℝ)^2 ≤ H*R →
      |(∫ s in (0 : ℝ)..R, ∫ t in A..A+H, ‖xiCriticalPolynomial N (t+s)‖^2) -
        H*R*(log N^4/(4*π^2) + divisorSquareCubicCoeff*log N^3)| ≤
          K*(H*R)*(1+log N)^2 := by
  obtain ⟨B,hB,hb⟩ := xiCriticalPolynomial_double_mean_error
  obtain ⟨C,hC,hc⟩ := abs_harmonicDivisorSquare_sub_two_terms
  refine ⟨B+C,by positivity,fun N A H R hN hH hR hNR => ?_⟩
  have he := hb N A (A+H) 0 R hN
  rw [sub_zero,add_sub_cancel_left,← mul_assoc,mul_comm R H] at he
  have hd := hc N (by exact_mod_cast hN)
  rw [← xiCriticalEnergy_Icc] at hd
  have ht := mul_le_mul_of_nonneg_left hd (mul_nonneg hH hR)
  rw [← abs_of_nonneg (mul_nonneg hH hR),← abs_mul,mul_sub,
    abs_of_nonneg (mul_nonneg hH hR)] at ht
  have h := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hNR hB.le) (sq_nonneg _))
  exact ((abs_sub_le _ _ _).trans (add_le_add h ht)).trans_eq (by ring)

end Legendre.Zeta
