/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiSquareMixedLimit
public import Legendre.Layer4.FourthMoment.XiRightCoefficientEstimates
public import Legendre.Layer4.FourthMoment.XiLeftMixedCorrelation

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- The right-line remainder is disjoint from the critical polynomial.
In particular the mixed estimate has no height times diagonal term. -/
theorem norm_integral_xiRightFinite_mul_conj_critical_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → M ≤ N →
      ‖∫ t : ℝ in T/2..T,
        (∑ n ∈ Finset.Ioc M N, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)*
          star (xiCriticalPolynomial M t)‖ ≤ C*T*(1+Real.log M)^3 := by
  obtain ⟨B,hB,hCorr⟩ := norm_integral_xiMellinKernel_contour_mix_dirichlet_le
  obtain ⟨D,hD,hRight⟩ := xiRightIndexEnergy_le
  refine ⟨4*B*(D+(Real.pi+4)),by positivity,?_⟩
  intro M N T hT hM hMN
  let S := Finset.Ioc M N
  let U := Finset.Icc 1 M
  let a := fun n => if n ∈ S then verticalCoefficients zetaSquareCoefficient (1/2+1) n else 0
  let b := fun n => if n ∈ U then verticalCoefficients zetaSquareCoefficient (1/2) n else 0
  let L := 1+Real.log M
  have hS : S ⊆ Finset.Icc 1 N := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨hM.trans (Finset.mem_Ioc.mp hn).1.le,(Finset.mem_Ioc.mp hn).2⟩
  have hU : U ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl hMN
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hDiag : (∑ n ∈ Finset.Icc 1 N, ‖a n‖*‖b n‖) = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : n ∈ S
    · have hu : n ∉ U := fun hu => (Finset.mem_Ioc.mp hn).1.not_ge (Finset.mem_Icc.mp hu).2
      simp [b,hu]
    · simp [a,hn]
  have hBudget : (M : ℝ)*dirichletIndexEnergy N a+(M : ℝ)⁻¹*dirichletIndexEnergy N b ≤
      (D+(Real.pi+4))*L^3 := by
    have hb : dirichletIndexEnergy N b ≤ (Real.pi+4)*(M : ℝ)*L^3 := by
      rw [dirichletIndexEnergy_mask N U hU]
      exact xiCriticalIndexEnergy_le M hM
    apply (add_le_add (mul_le_mul_of_nonneg_left (hRight M N hM) hMp.le)
      (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hMp.le))).trans_eq
    dsimp only [L]
    field_simp
  have h := hCorr T 1 hT (by norm_num) le_rfl one_ne_zero N a b (√(M : ℝ))
    (Real.sqrt_pos.mpr hMp)
  rw [abs_one,div_one,Real.rpow_one,inv_pow,Real.sq_sqrt hMp.le,hDiag,mul_zero,add_zero] at h
  have hEq (t : ℝ) :
      (∑ n ∈ Finset.Ioc M N, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n) =
        (2*(Real.pi : ℂ))⁻¹*∫ u : ℝ,
          xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) (((1 : ℝ) : ℂ)+(u : ℂ)*I)*
            dirichletPolynomial N a (t+u) := by
    have hs : ∀ n ∈ S, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp (hS hn)).1
    rw [xiSquareIntegralTerm_sum_shift (by simp) S hs 1 zero_lt_one le_rfl]
    simp_rw [xiFiniteKernel,finiteMellin_original_polynomial S hs,subsetPolynomial_mask S _ N hS]
    rfl
  have hP (t : ℝ) : xiCriticalPolynomial M t = dirichletPolynomial N b t :=
    subsetPolynomial_mask U _ N hU t
  simp_rw [hEq,hP,mul_assoc,intervalIntegral.integral_const_mul]
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le_one).trans
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget (by norm_num : (0 : ℝ) ≤ 4))
    (mul_nonneg hB.le (zero_le_one.trans hT))).trans_eq
  dsimp only [L]
  ring

/-- The complete unreflected remainder has a cubic-log correlation with
the critical polynomial, uniformly for every cutoff up to the height. -/
theorem norm_integral_xiSmoothed_sub_mul_conj_critical_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      ‖∫ t : ℝ in T/2..T,
        (xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-xiCriticalPolynomial M t)*
          star (xiCriticalPolynomial M t)‖ ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨A,hA,hLeft⟩ := norm_integral_xiLeftRemainder_mul_conj_critical_le
  obtain ⟨B,hB,hRight⟩ := norm_integral_xiRightFinite_mul_conj_critical_le
  refine ⟨A+B,by positivity,?_⟩
  intro M T hT hM hMT
  let P := xiCriticalPolynomial M
  let H := fun t : ℝ => ∑ n ∈ Finset.Icc 1 M, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let F := fun t : ℝ => xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)
  have hp : Continuous P := subsetPolynomial_continuous _ _
  have hsub : uIcc (T/2) T ⊆ Icc (-T) T := by
    rw [uIcc_of_le (by linarith : T/2 ≤ T)]
    exact fun t ht => ⟨by linarith only [ht.1,hT],ht.2⟩
  have hh : ContinuousOn H (uIcc (T/2) T) :=
    (xiFiniteSquare_continuousOn _ (fun _ hn => (Finset.mem_Icc.mp hn).1) T hT).mono hsub
  have hf : ContinuousOn F (uIcc (T/2) T) :=
    (xiSmoothedZetaSquare_continuousOn T hT).mono hsub
  have hTail := norm_integral_xiSquare_tail_mul_le T hT M hM (fun t => star (P t)) hp.star
    (B*T*(1+Real.log M)^3) (fun N hMN => hRight M N T hT hM hMN)
  have hL : (1+Real.log M)^3 ≤ (1+Real.log T)^3 := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    exact pow_le_pow_left₀ (by linarith only [Real.log_nonneg hm])
      (add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hm) hMT) 1) _
  have he (t : ℝ) : (F t-P t)*star (P t) =
      (H t-P t)*star (P t)+(F t-H t)*star (P t) := by ring
  change ‖∫ t : ℝ in T/2..T, (F t-P t)*star (P t)‖ ≤ _
  simp_rw [he]
  rw [intervalIntegral.integral_add (f := fun t => (H t-P t)*star (P t))
    (g := fun t => (F t-H t)*star (P t))
    ((hh.sub hp.continuousOn).mul hp.star.continuousOn).intervalIntegrable
    ((hf.sub hh).mul hp.star.continuousOn).intervalIntegrable]
  apply (norm_add_le _ _).trans
  exact (add_le_add (hLeft M T hT hM hMT)
    (hTail.trans (mul_le_mul_of_nonneg_left hL (mul_nonneg hB.le (zero_le_one.trans hT))))).trans_eq
    (by ring)

end Legendre.Zeta
