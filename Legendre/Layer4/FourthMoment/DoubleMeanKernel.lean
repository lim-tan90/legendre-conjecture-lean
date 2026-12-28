/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DivisorPairWeight

@[expose] public section
namespace Legendre.Density.Moment
open Complex MeasureTheory

private theorem translated_diagonal (S : Finset ℕ) (a : ℕ → ℂ) (A B s : ℝ) :
    Complex.ofReal (∫ t in A..B, ‖subsetPolynomial S a (t+s)‖^2) =
      Complex.ofReal ((B-A)*coefficientEnergy S a) +
        ∑ m ∈ S, ∑ n ∈ S.erase m, a m*star (a n)*
          oscillatoryKernel (Real.log n-Real.log m) A B * realPhase (Real.log n-Real.log m) s := by
  let b := fun n : ℕ => a n*realPhase (-Real.log n) s
  have he : coefficientEnergy S b = coefficientEnergy S a := by
    simp [coefficientEnergy,b,norm_realPhase]
  simp_rw [subsetPolynomial_add]
  change Complex.ofReal (∫ t in A..B, ‖exponentialSum S b (fun n => -Real.log n) t‖^2) = _
  rw [integral_exponentialSum_diagonal,he]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  simp only [b,star_mul,neg_sub_neg]
  rw [show Real.log n-Real.log m = -Real.log m- -Real.log n by ring,← realPhase_mul_conj]
  ring

private theorem averaged_kernel_identity (S : Finset ℕ) (a : ℕ → ℂ) (A B C D : ℝ) :
    Complex.ofReal ((∫ s in C..D, ∫ t in A..B, ‖subsetPolynomial S a (t+s)‖^2) -
      (D-C)*((B-A)*coefficientEnergy S a)) =
      ∑ m ∈ S, ∑ n ∈ S.erase m, a m*star (a n)*
        oscillatoryKernel (Real.log n-Real.log m) A B *
        oscillatoryKernel (Real.log n-Real.log m) C D := by
  let f := fun m n s => a m*star (a n)*
    oscillatoryKernel (Real.log n-Real.log m) A B * realPhase (Real.log n-Real.log m) s
  have hc (m n : ℕ) : Continuous (f m n) := continuous_const.mul (continuous_realPhase _)
  have hs (m : ℕ) : Continuous (fun s => ∑ n ∈ S.erase m, f m n s) :=
    continuous_finsetSum _ (fun n _ => hc m n)
  have hi := (continuous_finsetSum S (fun m _ => hs m)).intervalIntegrable C D (μ := volume)
  rw [ofReal_sub,← intervalIntegral.integral_ofReal]
  simp_rw [translated_diagonal]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,Complex.real_smul,ofReal_mul (D-C),add_sub_cancel_left,
    intervalIntegral.integral_finsetSum (fun m _ => (hs m).intervalIntegrable C D)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hc m n).intervalIntegrable C D)]
  apply Finset.sum_congr rfl
  intro n hn
  exact intervalIntegral.integral_const_mul _ _

/-- Averaging over two intervals gives a squared reciprocal frequency gap. -/
theorem abs_double_mean_sub_diagonal (N : ℕ) (a : ℕ → ℂ) (A B C D : ℝ) :
    |(∫ s in C..D, ∫ t in A..B, ‖dirichletPolynomial N a (t+s)‖^2) -
      (D-C)*((B-A)*coefficientEnergy (Finset.Icc 1 N) a)| ≤
      4*∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖*‖a n‖*((Real.log n-Real.log m)⁻¹)^2 := by
  let S := Finset.Icc 1 N
  change |(∫ s in C..D, ∫ t in A..B, ‖subsetPolynomial S a (t+s)‖^2) -
    (D-C)*((B-A)*coefficientEnergy S a)| ≤ _
  rw [← Real.norm_eq_abs,← Complex.norm_real,averaged_kernel_identity S a]
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset m S)
    (fun i _ _ => by positivity))
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hne,hn⟩ := Finset.mem_erase.mp hn
  have hp (k : ℕ) (hk : k ∈ S) : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hgap : Real.log n-Real.log m ≠ 0 := by
    intro h
    have he := Real.strictMonoOn_log.injOn (hp n hn) (hp m hm) (sub_eq_zero.mp h)
    exact hne (by exact_mod_cast he)
  simp only [norm_mul,norm_star]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (norm_oscillatoryKernel_le hgap A B)
    (by positivity)) (norm_oscillatoryKernel_le hgap C D) (by positivity) (by positivity)).trans_eq
  rw [mul_assoc (‖a m‖*‖a n‖),← sq, div_pow,sq_abs,inv_pow]
  ring

end Legendre.Density.Moment
