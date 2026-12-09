/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.HarmonicConvolution
public import Legendre.Layer4.CriticalPolynomialMean
public import Mathlib.NumberTheory.AbelSummation

@[expose] public section
namespace Legendre.Density.Moment

open MeasureTheory Set

private theorem sum_Icc_from_zero_eq_from_one {R : Type*} [AddCommMonoid R]
    (N : ℕ) (a : ℕ → R) (ha : a 0 = 0) :
    (∑ n ∈ Finset.Icc 0 N, a n) = ∑ n ∈ Finset.Icc 1 N, a n := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons,ha,zero_add]
  congr 1

/-- Power weights below the harmonic exponent preserve the cubic
logarithm of the summatory divisor-square bound. -/
theorem sum_divisor_square_rpow_neg_le (N : ℕ) (hN : 1 ≤ N) {p : ℝ}
    (hp : 0 ≤ p) (hp₁ : p < 1) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^2*(n : ℝ)^(-p)) ≤
      (N : ℝ)^(1-p)*(1+Real.log N)^3/(1-p) := by
  let c := fun n : ℕ => (n.divisors.card : ℝ)^2
  let f := fun x : ℝ => x^(-p)
  let g := fun x : ℝ => (-p)*x^(-p-1)
  let L := (1+Real.log N)^3
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : 0 < 1-p := sub_pos.mpr hp₁
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hL : 0 ≤ L := by dsimp [L]; exact pow_nonneg (by linarith only [Real.log_nonneg hN₁]) _
  have hc : c 0 = 0 := by simp [c]
  have hfD (x : ℝ) (hx : x ∈ Icc (1 : ℝ) N) : HasDerivAt f (g x) x := by
    have h := Real.hasDerivAt_rpow_const (p := -p)
      (.inl (zero_lt_one.trans_le hx.1).ne')
    exact h
  have hfI : IntegrableOn (deriv f) (Icc (1 : ℝ) N) := by
    have hcont : ContinuousOn g (Icc (1 : ℝ) N) := by
      apply continuousOn_const.mul
      intro x hx
      have hh := (Real.hasDerivAt_rpow_const (p := -p-1)
        (.inl (zero_lt_one.trans_le hx.1).ne')).continuousAt
      exact hh.continuousWithinAt
    apply hcont.integrableOn_Icc.congr_fun _ measurableSet_Icc
    intro t ht
    exact (hfD t ht).deriv.symm
  have h := sum_mul_eq_sub_integral_mul₀' c hc N (fun t ht => (hfD t ht).differentiableAt) hfI
  rw [sum_Icc_from_zero_eq_from_one N c hc,
    sum_Icc_from_zero_eq_from_one N (fun n => f n*c n) (by rw [hc,mul_zero])] at h
  have hS : (∫ t in Ioc (1 : ℝ) N, -(deriv f t)*(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)) ≤
      p*L*((N : ℝ)^(1-p)/(1-p)) := by
    have hI := integrableOn_mul_sum_Icc (m := 0) c (by norm_num : 0 ≤ (1 : ℝ)) hfI.neg
    have hW : ContinuousOn (fun t : ℝ => p*t^(-p)*L) (Icc 1 N) := by
      refine (continuousOn_const.mul ?_).mul continuousOn_const
      intro t ht
      exact (hfD t ht).continuousAt.continuousWithinAt
    have hpt : ∀ t ∈ Ioc (1 : ℝ) N, -(deriv f t)*(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ≤
        p*t^(-p)*L := by
      intro t ht
      have ht₁ : 1 ≤ t := ht.1.le
      have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
      have htN : t ≤ N := ht.2
      have hFloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht₀.le
      have hFloor₁ : (1 : ℝ) ≤ ⌊t⌋₊ := by
        exact_mod_cast (Nat.one_le_floor_iff _).2 ht₁
      have hlog : (1+Real.log (⌊t⌋₊ : ℝ))^3 ≤ L := by
        apply pow_le_pow_left₀ (by linarith only [Real.log_nonneg hFloor₁])
        exact add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hFloor₁) (hFloor.trans htN)) 1
      have hs : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ≤ t*L := by
        rw [sum_Icc_from_zero_eq_from_one _ c hc]
        exact (Detector.Arithmetic.DivisorSquareMean.divisor_square_mean ⌊t⌋₊).trans
          (mul_le_mul hFloor hlog (pow_nonneg (by linarith only [Real.log_nonneg hFloor₁]) _) ht₀.le)
      rw [(hfD t (Ioc_subset_Icc_self ht)).deriv]
      dsimp only [g]
      simp only [neg_mul,neg_neg]
      apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
      rw [show p*t^(-p-1)*(t*L) = p*(t^(-p-1)*t)*L by ring,
        ← Real.rpow_add_one ht₀.ne',show -p-1+1 = -p by ring]
    refine (setIntegral_mono_on (hI.mono_set Ioc_subset_Icc_self)
      (hW.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hpt).trans ?_
    rw [← intervalIntegral.integral_of_le hN₁,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith only [hp₁])),
      show -p+1 = 1-p by ring,Real.one_rpow]
    have he : ((N : ℝ)^(1-p)-1)/(1-p) ≤ (N : ℝ)^(1-p)/(1-p) :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hden.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp) hL).trans_eq (by ring)
  have hMain : f N*(∑ n ∈ Finset.Icc 1 N, c n) ≤ (N : ℝ)^(1-p)*L := by
    have hs := Detector.Arithmetic.DivisorSquareMean.divisor_square_mean N
    apply (mul_le_mul_of_nonneg_left hs (by dsimp [f]; positivity)).trans_eq
    dsimp only [f,L]
    rw [← mul_assoc,← Real.rpow_add_one hN₀.ne',show -p+1 = 1-p by ring]
  have hEq : (∑ n ∈ Finset.Icc 1 N, f n*c n) =
      f N*(∑ n ∈ Finset.Icc 1 N, c n)+
      (∫ t in Ioc (1 : ℝ) N, -(deriv f t)*(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)) := by
    rw [h,sub_eq_add_neg,← integral_neg]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    ring
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, f n*c n := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [f,c,mul_comm]
    _ ≤ (N : ℝ)^(1-p)*L+p*L*((N : ℝ)^(1-p)/(1-p)) :=
      hEq.le.trans (add_le_add hMain hS)
    _ = _ := by
      dsimp only [L]
      field_simp [hden.ne']
      ring

/-- Partial summation charges the quarter-line divisor coefficient energy
only three logarithms and the square root of the length. -/
theorem sum_divisor_square_inv_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^2/√(n : ℝ)) ≤
      2*√(N : ℝ)*(1+Real.log N)^3 := by
  have h := sum_divisor_square_rpow_neg_le N hN (p := 1/2) (by norm_num) (by norm_num)
  have he :
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^2/√(n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^2*(n : ℝ)^(-(1/2 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.rpow_neg (Nat.cast_nonneg _),← Real.sqrt_eq_rpow,div_eq_mul_inv]
  rw [he]
  apply h.trans_eq
  rw [show (1 : ℝ)-1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  ring

private noncomputable def sqrtArithmeticFunction : ArithmeticFunction ℝ :=
  ⟨fun n => √(n : ℝ), by simp⟩

private theorem sqrtArithmeticFunction_conv_self (n : ℕ) :
    (sqrtArithmeticFunction*sqrtArithmeticFunction) n = (n.divisors.card : ℝ)*√(n : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  have h : (∑ p ∈ n.divisorsAntidiagonal,
      sqrtArithmeticFunction p.1*sqrtArithmeticFunction p.2) =
      ∑ _p ∈ n.divisorsAntidiagonal, √(n : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    change √(p.1 : ℝ)*√(p.2 : ℝ) = _
    rw [← Real.sqrt_mul (Nat.cast_nonneg p.1),← Nat.cast_mul,hprod]
  rw [h,← Nat.map_div_right_divisors]
  simp [nsmul_eq_mul]

private theorem sqrt_div_natCast {n : ℕ} (hn : 0 < n) : √(n : ℝ)/(n : ℝ) = (√(n : ℝ))⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_eq_iff hnR.ne').2
  calc
    _ = (√(n : ℝ))⁻¹*(√(n : ℝ)*√(n : ℝ)) := by
      rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 hnR).ne',one_mul]
    _ = _ := by rw [Real.mul_self_sqrt hnR.le]

/-- The absolute critical divisor coefficients have a single logarithm. -/
theorem sum_divisor_inv_sqrt_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)/√(n : ℝ)) ≤
      2*√(N : ℝ)*(1+Real.log N) := by
  have he := sum_harmonic_convolution sqrtArithmeticFunction sqrtArithmeticFunction N
  simp_rw [sqrtArithmeticFunction_conv_self,mul_div_assoc] at he
  have heL : (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)/√(n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)*(√(n : ℝ)/(n : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [sqrt_div_natCast (Finset.mem_Icc.mp hn).1,div_eq_mul_inv]
  rw [heL,he]
  have hs : (∑ a ∈ Finset.Icc 1 N, (a : ℝ)⁻¹) ≤ 1+Real.log N := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log N
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (2*√(N : ℝ))*(a : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro a ha
      have ha₀ : 0 < a := (Finset.mem_Icc.mp ha).1
      have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
      change √(a : ℝ)/(a : ℝ)*(∑ b ∈ Finset.Icc 1 (N/a), √(b : ℝ)/(b : ℝ)) ≤ _
      rw [sqrt_div_natCast ha₀,Finset.sum_congr rfl (fun b hb => sqrt_div_natCast (Finset.mem_Icc.mp hb).1)]
      calc
        _ ≤ (√(a : ℝ))⁻¹*(2*√((N/a : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le (N/a)) (by positivity)
        _ ≤ (√(a : ℝ))⁻¹*(2*√((N : ℝ)/(a : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((Nat.cast_div_le : ((N/a : ℕ) : ℝ) ≤ (N : ℝ)/(a : ℝ))))
            (by norm_num)
        _ = _ := by
          rw [Real.sqrt_div (Nat.cast_nonneg N),div_eq_mul_inv]
          have he : (√(a : ℝ))⁻¹*(√(a : ℝ))⁻¹ = (a : ℝ)⁻¹ := by
            rw [← mul_inv_rev,Real.mul_self_sqrt haR.le]
          calc
            _ = (2*√(N : ℝ))*((√(a : ℝ))⁻¹*(√(a : ℝ))⁻¹) := by ring
            _ = _ := by rw [he]
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity)

end Legendre.Density.Moment
