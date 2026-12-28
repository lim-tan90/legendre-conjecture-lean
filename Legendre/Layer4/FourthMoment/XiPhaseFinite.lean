/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiPhaseContour
public import Legendre.Layer4.FourthMoment.XiCriticalCoefficientEstimates

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- The left shift of a finite contour against a short polynomial incurs
only the factor H^(1/4) in the first coefficient mass. -/
theorem xiQuarter_subset_mass_le (H : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 H) :
    (∑ n ∈ S, ‖verticalCoefficients zetaSquareCoefficient (1/4) n‖) ≤
      (H : ℝ)^(1/4 : ℝ)*(∑ n ∈ Finset.Icc 1 H, ‖verticalCoefficients zetaSquareCoefficient (1/2) n‖) := by
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)).trans
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hn₀,hnH⟩ := Finset.mem_Icc.mp hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hnR.le (show (n : ℝ) ≤ H by exact_mod_cast hnH)
      (by norm_num : (0 : ℝ) ≤ 1/4)) (norm_nonneg _))
  rw [norm_verticalCoefficients _ _ hn₀,norm_verticalCoefficients _ _ hn₀,
    mul_left_comm,← Real.rpow_add hnR,show (1/4 : ℝ)+ -(1/2) = -(1/4) by norm_num]

/-- Below the stationary frequency, a finite contour block paired
against a critical polynomial costs the product of the two masses
times at most a linear factor in the relative block length. -/
theorem norm_integral_xiFinite_mul_phase_polynomial_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (H M : ℕ) (T : ℝ), 1 ≤ T → T ≤ (H : ℝ) →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 H →
      (∀ n ∈ S, ∀ m ∈ Finset.Icc 1 M, ∀ t ∈ Icc (T/2) T,
        1+Real.log n+Real.log m ≤ xiCriticalFrequency t) →
      ‖∫ t : ℝ in T/2..T,
        (∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)*
          (xiCriticalPhase t*xiCriticalPolynomial M t)‖ ≤
        C*((H : ℝ)/T)*(2*√(H : ℝ)*(1+Real.log H))*(2*√(M : ℝ)*(1+Real.log M)) := by
  obtain ⟨B,hB,hContour⟩ := norm_integral_xiPhase_contour_pair_le
  refine ⟨2+4*B,by positivity,?_⟩
  intro H M T hT hTH S hS hgap
  let U := Finset.Icc 1 M
  let a := verticalCoefficients zetaSquareCoefficient (1/4)
  let b := verticalCoefficients zetaSquareCoefficient (1/2)
  let P := subsetPolynomial S b
  let Q := fun t => xiCriticalPhase t*xiCriticalPolynomial M t
  let F := fun t : ℝ => ∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let A := ∑ n ∈ Finset.Icc 1 H, ‖b n‖
  let D := ∑ m ∈ U, ‖b m‖
  let R := (H : ℝ)/T
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hR : 1 ≤ R := (one_le_div ht).mpr hTH
  have hR' : T^(-(1/4 : ℝ))*(H : ℝ)^(1/4 : ℝ) ≤ R := by
    rw [Real.rpow_neg ht.le,← div_eq_inv_mul,← Real.div_rpow (Nat.cast_nonneg H) ht.le]
    exact Real.rpow_le_self_of_one_le hR (by norm_num)
  have hs : ∀ n ∈ S, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp (hS hn)).1
  have hAB : T/2 ≤ T := by linarith only [hT]
  have hsub : uIcc (T/2) T ⊆ Icc (-T) T := by
    rw [uIcc_of_le hAB]
    exact fun t h => ⟨by linarith only [h.1,hT],h.2⟩
  have hf : ContinuousOn F (uIcc (T/2) T) := (xiFiniteSquare_continuousOn S hs T hT).mono hsub
  have hp : Continuous P := subsetPolynomial_continuous _ _
  have hθ := continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
  have hq : Continuous Q := hθ.mul (subsetPolynomial_continuous U b)
  have hP : ‖∫ t : ℝ in T/2..T, P t*Q t‖ ≤ 2*R*A*D := by
    apply (norm_integral_xiCriticalPhase_pair_le S U b b (by positivity) hAB hgap).trans
    have hs' : (∑ n ∈ S, ‖b n‖) ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hR]) hs' (by positivity) (by linarith only [hR])) hD
  have hE : ‖∫ t : ℝ in T/2..T, (F t-P t)*Q t‖ ≤ 4*B*R*A*D := by
    have hc := hContour T (-(1/4)) hT le_rfl (by norm_num) (by norm_num) S U a b hgap
    rw [abs_of_neg (by norm_num : -(1/4 : ℝ) < 0),neg_neg] at hc
    have he (t : ℝ) : F t-P t = (2*(Real.pi : ℂ))⁻¹*
        ∫ u : ℝ, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) (((-(1/4) : ℝ) : ℂ)+(u : ℂ)*I)*
          subsetPolynomial S a (t+u) := xiSquareIntegralTerm_sum_sub_critical_polynomial t S hs
    simp_rw [he,mul_assoc (2*(Real.pi : ℂ))⁻¹,intervalIntegral.integral_const_mul]
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le_one).trans
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ hD
    apply (mul_le_mul_of_nonneg_left (xiQuarter_subset_mass_le H S hS)
      (by positivity : 0 ≤ B/(1/4)*T^(-(1/4 : ℝ)))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ 4*B)) hA)
    exact le_of_eq (by ring)
  have h₁ : IntervalIntegrable (fun t => (F t-P t)*Q t) volume (T/2) T :=
    ((hf.sub hp.continuousOn).mul hq.continuousOn).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => P t*Q t) volume (T/2) T := (hp.mul hq).intervalIntegrable _ _
  have he (t : ℝ) : F t*Q t = (F t-P t)*Q t+P t*Q t := by ring
  change ‖∫ t : ℝ in T/2..T, F t*Q t‖ ≤ _
  simp_rw [he]
  rw [intervalIntegral.integral_add h₁ h₂]
  apply ((norm_add_le _ _).trans (add_le_add hE hP)).trans
  rw [show 4*B*R*A*D+2*R*A*D = (2+4*B)*R*A*D by ring]
  have hR₀ := zero_le_one.trans hR
  exact mul_le_mul (mul_le_mul_of_nonneg_left (xiCriticalCoefficients_abs_mass_le H) (by positivity))
    (xiCriticalCoefficients_abs_mass_le M) hD
    (mul_nonneg (by positivity) (hA.trans (xiCriticalCoefficients_abs_mass_le H)))

end Legendre.Zeta
