/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.PrimeCriterion
public import Legendre.DirichletSpacing

/-! # Harmonic bounds for the Perron error at integral endpoints -/
@[expose] public section
namespace Legendre.Zeta
open Density ArithmeticFunction

/-- Dividing by the frequency before summing avoids paying a factor of
the endpoint in the reciprocal logarithmic gap estimate. -/
theorem inv_log_gap_div_le {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    (1 / |Real.log m - Real.log n|) / n ≤ 1/n + 1/|m-n| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm, abs_sub_comm m, abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr (Real.strictMonoOn_log hm hn h))]
    refine (div_le_div_of_nonneg_right (inv_log_gap_le hm h le_rfl) hn.le).trans ?_
    rw [div_right_comm, div_self hn.ne']
    exact le_add_of_nonneg_left (by positivity)
  · rw [abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr (Real.strictMonoOn_log hn hm h))]
    refine (div_le_div_of_nonneg_right (inv_log_gap_le hn h le_rfl) hn.le).trans_eq ?_
    have hd := sub_pos.mpr h
    field_simp
    ring

theorem perronScalarError_integer_le {m n σ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : 1 ≤ σ) (hu : σ ≤ 2) :
    perronScalarError (m/n) σ ≤ 2 * m^σ / Real.pi * (1/n + 1/|m-n|) := by
  have hp : 0 < m := by linarith
  have hq : 0 < n := by linarith
  unfold perronScalarError
  split
  · rename_i he
    have heq := (div_eq_one_iff_eq hq.ne').mp he
    subst n
    rw [sub_self, abs_zero, div_zero, add_zero]
    calc
      _ ≤ 2 / Real.pi := div_le_div_of_nonneg_right hu Real.pi_pos.le
      _ ≤ 2 * m ^ σ / Real.pi * (1 / m) := by
        have hpow := Real.self_le_rpow_of_one_le hm hs
        field_simp
        linarith
  · rename_i he
    have hne := mt (div_eq_one_iff_eq hq.ne').mpr he
    rw [Real.log_div hp.ne' hq.ne', Real.div_rpow hp.le hq.le]
    have hgap := (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 1 / |Real.log m - Real.log n|) hq
      (Real.self_le_rpow_of_one_le hn hs)).trans (inv_log_gap_div_le hp hq hne)
    exact le_trans (by ring : _ = 2 * m^σ / Real.pi *
      ((1 / |Real.log m - Real.log n|) / n^σ)).le
      (mul_le_mul_of_nonneg_left hgap (by positivity))

/-- Explicit harmonic control at integers, including the diagonal n = m. -/
theorem perronErrorUpper_integer_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hs : 1 < σ) (hu : σ ≤ 2) :
    perronErrorUpper m σ ≤
      Real.log (2*m : ℕ) * (2 * (m : ℝ)^σ / Real.pi) * (3*(1+Real.log (2*m : ℕ))) +
      (2 * (m : ℝ)^σ / (Real.pi * Real.log 2)) * ((2 / (σ - 1)) * (1 + 2 / (σ - 1))) := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let N := 2*m
  have hmN : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm,by unfold N; omega⟩
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by unfold N; omega)
  have hfloor : ⌊2*(m : ℝ)⌋₊ = N := by
    rw [show 2*(m : ℝ) = (N : ℝ) by simp [N], Nat.floor_natCast]
  have hr : Finset.range (N+1) = insert 0 (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  unfold perronErrorUpper
  apply add_le_add_left
  rw [hfloor,hr,Finset.sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, norm_zero, zero_mul, zero_add]
  let A := Real.log N * (2 * (m : ℝ)^σ / Real.pi)
  have ha : 0 ≤ A := mul_nonneg (Real.log_nonneg hn) (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, A * (1/(n : ℝ) + 1/|(m : ℝ)-n|) := by
      refine Finset.sum_le_sum fun n h => ?_
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h).1
      have hpos : 0 < (n : ℝ) := by linarith
      have hlog := (vonMangoldt_le_log (n := n)).trans
        (Real.log_le_log hpos (by exact_mod_cast (Finset.mem_Icc.mp h).2 : (n : ℝ) ≤ N))
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      unfold A
      rw [mul_assoc]
      exact mul_le_mul hlog (perronScalarError_integer_le hm' hn' hs.le hu)
        (perronScalarError_nonneg (by positivity) (by linarith)) (Real.log_nonneg hn)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← harmonic_real_eq_sum]
      exact mul_le_mul_of_nonneg_left
        (by linarith [sum_inv_abs_nat_gaps_le hmN,harmonic_le_one_add_log N] :
          (harmonic N : ℝ) + (∑ n ∈ Finset.Icc 1 N, 1/|(m : ℝ)-n|) ≤ 3*(1+Real.log N)) ha

end Legendre.Zeta
