/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.ZetaSquareSeries
public import Mathlib.Analysis.PSeries
public import Legendre.Layer4.SmoothedDivisorMoment
public import Legendre.Layer4.FourthMoment.DirichletMixedMean
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace Legendre.Density

/-- Restrict both sums in the index budget to the support of the mask. -/
theorem dirichletIndexEnergy_mask (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (a : ℕ → ℂ) :
    dirichletIndexEnergy N (fun n => if n ∈ S then a n else 0) =
      Real.pi*(∑ n ∈ S, (n : ℝ)*‖a n‖^2)+(∑ n ∈ S, ‖a n‖)^2 := by
  unfold dirichletIndexEnergy
  symm
  congr 1
  · congr 1
    exact (Finset.sum_congr rfl (fun n hn => by simp [hn])).trans
      (Finset.sum_subset hS (fun n _ hn => by simp [hn]))
  · congr 1
    exact (Finset.sum_congr rfl (fun n hn => by simp [hn])).trans
      (Finset.sum_subset hS (fun n _ hn => by simp [hn]))

end Legendre.Density

namespace Legendre.Zeta
open Set Density Density.Moment

/-- Integral test for the second factor in the right-line Cauchy estimate. -/
theorem sum_Ioc_three_halves_le (M N : ℕ) (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Ioc M N, (n : ℝ)^(-(3/2 : ℝ))) ≤ 2*(M : ℝ)^(-(1/2 : ℝ)) := by
  have hp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let f := fun n : ℕ => (n : ℝ)^(-(3/2 : ℝ))
  have hs : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x^(-(3/2 : ℝ))) M
    ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono
      (fun _ hx => lt_of_lt_of_le hp hx))
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hp)
    (fun x hx => Real.rpow_nonneg (hp.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hp] at ht
  have hs' : Summable (fun n => f (n+M+1)) := by
    simp_rw [Nat.add_assoc]
    exact (summable_nat_add_iff (M+1)).mpr hs
  calc
    _ = ∑ n ∈ Finset.range (N-M), f (n+M+1) := by
      symm
      apply Finset.sum_bij (fun n _ => n+M+1)
      · simp only [Finset.mem_range,Finset.mem_Ioc]; omega
      · intro a _ b _ h; omega
      · intro b hb
        rw [Finset.mem_Ioc] at hb
        exact ⟨b-M-1,Finset.mem_range.mpr (by omega),by omega⟩
      · intros; rfl
    _ ≤ ∑' n, f (n+M+1) := hs'.sum_le_tsum _ (fun _ _ => by unfold f; positivity)
    _ ≤ _ := ht.trans_eq (by rw [show -(3/2 : ℝ)+1 = -(1/2) by norm_num]; ring)

/-- The right-line index budget is uniform in the upper endpoint. Splitting
the absolute mass at exponent 3/4 keeps the logarithmic loss cubic. -/
theorem xiRightIndexEnergy_le :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 1 ≤ M →
      dirichletIndexEnergy N (fun n => if n ∈ Finset.Ioc M N then
        verticalCoefficients zetaSquareCoefficient (1/2+1) n else 0) ≤
          C*(M : ℝ)⁻¹*(1+Real.log M)^3 := by
  obtain ⟨B,hB,hbound⟩ := uniform_divisor_square_tail
  refine ⟨(Real.pi+2)*B,by positivity,?_⟩
  intro M N hM
  let S := Finset.Ioc M N
  let a := verticalCoefficients zetaSquareCoefficient (1/2+1)
  let f := fun n : ℕ => (n.divisors.card : ℝ)*(n : ℝ)^(-(3/4 : ℝ))
  let g := fun n : ℕ => (n : ℝ)^(-(3/4 : ℝ))
  let L := 1+Real.log M
  have hp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hS : S ⊆ Finset.Icc 1 N := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨hM.trans (Finset.mem_Ioc.mp hn).1.le,(Finset.mem_Ioc.mp hn).2⟩
  have hn (n : ℕ) (h : n ∈ S) : 0 < n := (Finset.mem_Icc.mp (hS h)).1
  have he : (∑ n ∈ S, (n : ℝ)*‖a n‖^2) ≤ B*(M : ℝ)⁻¹*L^3 := by
    have hb := hbound M N hM 1 (by norm_num)
    rw [show (1 : ℝ)-2*1 = -1 by norm_num,Real.rpow_neg_one] at hb
    apply le_trans _ hb
    apply Finset.sum_le_sum
    intro n h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn n h
    dsimp only [a]
    rw [verticalCoefficients_square_div _ _ _ (hn n h),zetaSquareCoefficient,Complex.norm_natCast,
      show (2 : ℝ)*(1/2+1) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast,
      show (-2 : ℝ)*1 = -(↑(2 : ℕ) : ℝ) by norm_num,Real.rpow_neg hn'.le,Real.rpow_natCast]
    field_simp
    exact le_rfl
  have hf : (∑ n ∈ S, f n^2) ≤ B*(M : ℝ)^(-(1/2 : ℝ))*L^3 := by
    have hb := hbound M N hM (3/4) (by norm_num)
    rw [show (1 : ℝ)-2*(3/4) = -(1/2) by norm_num] at hb
    apply le_trans _ hb
    apply Finset.sum_le_sum
    intro n _
    dsimp only [f]
    rw [mul_pow,← Real.rpow_natCast ((n : ℝ)^(-(3/4 : ℝ))) 2,← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hg : (∑ n ∈ S, g n^2) ≤ 2*(M : ℝ)^(-(1/2 : ℝ)) := by
    apply le_trans _ (sum_Ioc_three_halves_le M N hM)
    apply Finset.sum_le_sum
    intro n _
    dsimp only [g]
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have ha : (∑ n ∈ S, ‖a n‖) = ∑ n ∈ S, f n*g n := by
    apply Finset.sum_congr rfl
    intro n h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn n h
    dsimp only [a,f,g]
    rw [norm_verticalCoefficients _ _ (hn n h),zetaSquareCoefficient,Complex.norm_natCast,
      mul_assoc,← Real.rpow_add hn',show -(3/4 : ℝ)+ -(3/4) = -(1/2+1) by norm_num]
  have hm : (∑ n ∈ S, ‖a n‖)^2 ≤ 2*B*(M : ℝ)⁻¹*L^3 := by
    rw [ha]
    apply (Finset.sum_mul_sq_le_sq_mul_sq S f g).trans
    apply (mul_le_mul hf hg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      ((Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hf)).trans_eq
    rw [show (M : ℝ)⁻¹ = (M : ℝ)^(-(1/2 : ℝ))*(M : ℝ)^(-(1/2 : ℝ)) by
      rw [← Real.rpow_add hp,show -(1/2 : ℝ)+ -(1/2) = -1 by norm_num,Real.rpow_neg_one]]
    ring
  rw [dirichletIndexEnergy_mask N S hS]
  exact (add_le_add (mul_le_mul_of_nonneg_left he Real.pi_pos.le) hm).trans_eq (by unfold L; ring)

end Legendre.Zeta
