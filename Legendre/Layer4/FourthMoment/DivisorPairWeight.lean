/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.ShiftedDivisorCorrelation
public import Legendre.Layer4.FourthMoment.ShiftedDivisorMean

@[expose] public section
namespace Legendre.Density.Moment
open Real

private noncomputable def pairWeight (m n : ℕ) :=
  (m.divisors.card : ℝ)*(n.divisors.card : ℝ)/((n : ℝ)-m)^2

private theorem pairWeight_sum (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, pairWeight m n) =
      2*∑ h ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N-h), pairWeight m (m+h) := by
  let S := Finset.Icc 1 N
  let f := fun m n => if m < n then pairWeight m n else 0
  have he (m n : ℕ) : pairWeight m n = f m n + f n m := by
    rcases lt_trichotomy m n with h|h|h
    · simp [f,h,not_lt.mpr h.le]
    · subst n; simp [f,pairWeight]
    · simp only [f,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),zero_add,pairWeight]
      rw [mul_comm,← neg_sub (n : ℝ),neg_sq]
  have hr (m : ℕ) : (∑ n ∈ S, f m n) =
      ∑ h ∈ S, if m+h ≤ N then pairWeight m (m+h) else 0 := by
    unfold f
    rw [← Finset.sum_filter,← Finset.sum_filter]
    apply Finset.sum_bij (fun n _ => n-m)
    · intro n hn
      simp only [S,Finset.mem_filter,Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn n' hn' h
      simp only [Finset.mem_filter] at hn hn'
      omega
    · intro h hh
      refine ⟨m+h,?_,by omega⟩
      simp only [S,Finset.mem_filter,Finset.mem_Icc] at hh ⊢
      omega
    · intro n hn
      rw [Nat.add_sub_of_le (Finset.mem_filter.mp hn).2.le]
  have hl : (∑ m ∈ S, ∑ n ∈ S, f m n) =
      ∑ h ∈ S, ∑ m ∈ Finset.Icc 1 (N-h), pairWeight m (m+h) := by
    simp_rw [hr]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    omega
  calc
    _ = (∑ m ∈ S, ∑ n ∈ S, f m n)+(∑ m ∈ S, ∑ n ∈ S, f n m) := by
      simp_rw [S,he,Finset.sum_add_distrib]
    _ = _ := by rw [Finset.sum_comm (s := S) (t := S) (f := fun m n => f n m),hl,two_mul]

theorem pairWeight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (m.divisors.card : ℝ)*(n.divisors.card : ℝ)/((n : ℝ)-m)^2) ≤ C*N*(1+log N)^2 := by
  let w := fun h : ℕ => (1+log h)/(h : ℝ)^2
  have hw : ∀ h, 0 ≤ w h := by
    intro h
    cases h with
    | zero => simp [w]
    | succ h =>
      have := log_nonneg (show (1 : ℝ) ≤ h+1 by simp)
      unfold w
      push_cast
      positivity
  have hs : Summable w := by
    have h := hasSum_zeta_two.summable.add (summable_log_pow_div_sq 0)
    simpa [w,add_div,inv_pow] using h
  refine ⟨1+16*(∑' h, w h),by have : 0 ≤ ∑' h, w h := tsum_nonneg hw; positivity,fun N hN => ?_⟩
  change (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, pairWeight m n) ≤ _
  rw [pairWeight_sum]
  have ht (h : ℕ) (hh : h ∈ Finset.Icc 1 N) :
      (∑ m ∈ Finset.Icc 1 (N-h), pairWeight m (m+h)) ≤ 8*N*(1+log N)^2*w h := by
    simp only [pairWeight,Nat.cast_add,add_sub_cancel_left,← Finset.sum_div]
    apply (div_le_div_of_nonneg_right
      (shifted_divisor_correlation hN (Finset.mem_Icc.mp hh).1) (sq_nonneg _)).trans_eq
    unfold w
    ring
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [← Finset.mul_sum]
  have hh := hs.sum_le_tsum (Finset.Icc 1 N) (fun i _ => hw i)
  have hi := mul_le_mul_of_nonneg_right hh (show 0 ≤ 16*N*(1+log N)^2 by positivity)
  linarith only [hi,show 0 ≤ (N : ℝ)*(1+log N)^2 by positivity]

end Legendre.Density.Moment
