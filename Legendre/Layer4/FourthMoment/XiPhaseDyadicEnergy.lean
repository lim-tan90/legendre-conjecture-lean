/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalCoefficientEstimates

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- Each halving of the critical cutoff costs at most one cubic logarithm,
including the final step from one to zero. -/
theorem xiCriticalEnergy_half_le (M : ℕ) :
    xiCriticalEnergy (Finset.Ioc (M/2) M) ≤ 2*(1+Real.log M)^3 := by
  by_cases hM : M = 0
  · simp [hM,xiCriticalEnergy,coefficientEnergy]
  have hp : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  let S := Finset.Ioc (M/2) M
  have hS : S ⊆ Finset.Icc 1 M := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    exact Finset.mem_Icc.mpr ⟨by omega,hn.2⟩
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ ∑ n ∈ S, 2*(n.divisors.card : ℝ)^2 := by
      unfold xiCriticalEnergy coefficientEnergy
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hn₀ : 0 < n := (Finset.mem_Icc.mp (hS hn)).1
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hMn : (M : ℝ) ≤ 2*n := by
        exact_mod_cast (show M ≤ 2*n from by have := (Finset.mem_Ioc.mp hn).1; omega)
      rw [verticalCoefficients_square_div _ _ _ hn₀,zetaSquareCoefficient,Complex.norm_natCast,
        show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one]
      apply (mul_le_mul_of_nonneg_right hMn (by positivity)).trans_eq
      field_simp
    _ ≤ 2*((M : ℝ)*(1+Real.log M)^3) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
          (Detector.Arithmetic.DivisorSquareMean.divisor_square_mean M)) (by norm_num)
    _ = _ := by ring

/-- The energy in the top k dyadic blocks grows at most linearly in k.
The estimate is uniform even when the lower cutoff rounds to zero. -/
theorem xiCriticalEnergy_top_blocks_le (M k : ℕ) :
    xiCriticalEnergy (Finset.Ioc (M/2^k) M) ≤
      2*(k : ℝ)*(1+Real.log M)^3 := by
  induction k with
  | zero => simp [xiCriticalEnergy,coefficientEnergy]
  | succ k ih =>
    let N := M/2^k
    have hN : N ≤ M := Nat.div_le_self _ _
    have hlog : 0 ≤ Real.log N := by
      by_cases h : N = 0
      · simp [h]
      exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    have hNM : Real.log N ≤ Real.log M := by
      by_cases h : N = 0
      · rw [h,Nat.cast_zero,Real.log_zero]
        by_cases hm : M = 0
        · simp [hm]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hN)
    have hstep := (xiCriticalEnergy_half_le N).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlog])
        (add_le_add_right hNM 1) 3) (by norm_num))
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    change xiCriticalEnergy (Finset.Ioc (N/2) M) ≤ _
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.div_le_self N 2) hN]
    unfold xiCriticalEnergy coefficientEnergy
    rw [Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    exact (add_le_add hstep ih).trans_eq (by push_cast; ring)

/-- The polynomial discarded from the short end of a frequency
rectangle costs O(k T log³ T) in mean square. -/
theorem xiCriticalPolynomial_top_blocks_mean_le (M k : ℕ) (T : ℝ)
    (hT : 1 ≤ T) (hMT : (M : ℝ) ≤ T) :
    (∫ t in Icc (T/2) T, ‖xiCriticalPolynomial M t-xiCriticalPolynomial (M/2^k) t‖^2) ≤
      (1+2*Real.pi)*T*(2*k*(1+Real.log T)^3) := by
  let N := M/2^k
  let S := Finset.Ioc N M
  let b := verticalCoefficients zetaSquareCoefficient (1/2)
  have hN : N ≤ M := Nat.div_le_self _ _
  have hS : S ⊆ Finset.Icc 1 M := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    exact Finset.mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le N) hn.1,hn.2⟩
  have he (t : ℝ) : xiCriticalPolynomial M t-xiCriticalPolynomial (M/2^k) t =
      subsetPolynomial S b t := by
    have hs : S = Finset.Icc 1 M \ Finset.Icc 1 N := by
      ext n
      simp only [S,Finset.mem_Ioc,Finset.mem_sdiff,Finset.mem_Icc]
      have hN₀ := Nat.zero_le N
      omega
    unfold xiCriticalPolynomial subsetPolynomial exponentialSum
    rw [hs,Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl hN)]
  have hlog : (1+Real.log M)^3 ≤ (1+Real.log T)^3 := by
    by_cases hm : M = 0
    · simp only [hm,Nat.cast_zero,Real.log_zero,add_zero,one_pow]
      exact one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hT))
    have hm' : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    exact pow_le_pow_left₀ (by linarith only [Real.log_nonneg hm'])
      (add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hm') hMT) 1) _
  simp_rw [he]
  have h := subsetPolynomial_mean S b M hS (T/2) T
  rw [intervalIntegral.integral_of_le (by linarith : T/2 ≤ T),← integral_Icc_eq_integral_Ioc] at h
  apply h.trans
  apply mul_le_mul _ ((xiCriticalEnergy_top_blocks_le M k).trans
    (mul_le_mul_of_nonneg_left hlog (by positivity))) (by unfold xiCriticalEnergy coefficientEnergy; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (mul_nonneg (by positivity) (zero_le_one.trans hT))
  linarith only [hT,mul_le_mul_of_nonneg_left hMT Real.pi_pos.le]

end Legendre.Zeta
