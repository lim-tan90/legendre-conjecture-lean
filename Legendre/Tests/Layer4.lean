/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Legendre.Layer4

/-!
# Independent consumers of the initial Layer 4 interface

The empty/singleton/two-term cases, coincident frequencies, translated
intervals, positive large-value thresholds, and uniform density conventions
are checked using only an ordinary import of the public facade.
-/

namespace Legendre.Tests

open Density MeasureTheory Filter Topology

/-- Empty polynomials contribute exactly zero, without a positive-length assumption. -/
theorem layer4_empty_consumer (a : ℕ → ℂ) (A B : ℝ) :
    (∫ t : ℝ in A..B, ‖dirichletPolynomial 0 a t‖^2) = 0 := by
  simp [dirichletPolynomial, exponentialSum]

/-- The index n=1 has zero frequency and gives exactly the energy diagonal. -/
theorem layer4_singleton_consumer (a : ℕ → ℂ) (A B : ℝ) :
    (∫ t : ℝ in A..B, ‖dirichletPolynomial 1 a t‖^2) = (B-A)*‖a 1‖^2 := by
  simp [dirichletPolynomial, exponentialSum, realPhase]

/-- Two distinct logarithmic frequencies give a concrete endpoint-independent error of 24. -/
theorem layer4_two_term_consumer (A B : ℝ) :
    |(∫ t : ℝ in A..B, ‖dirichletPolynomial 2 (fun _ => 1) t‖^2)-2*(B-A)| ≤ 24 := by
  have h := abs_integral_dirichletPolynomial_sub_diagonal_le 2 (fun _ => 1) A B
  norm_num [coefficientEnergy, harmonic, Finset.sum_Icc_succ_top] at h
  simpa only [mul_comm] using! h

/-- Coincident frequencies must retain their cross term; their squared amplitude is four. -/
theorem layer4_coincident_frequency_consumer (A B : ℝ) :
    (∫ t : ℝ in A..B,
      ‖exponentialSum ({0,1} : Finset ℕ) (fun _ => 1) (fun _ => 0) t‖^2) = 4*(B-A) := by
  norm_num [exponentialSum, realPhase, intervalIntegral.integral_const]
  ring

/-- Positive-threshold large-value bounds work on an interval containing negative times. -/
theorem layer4_large_values_consumer (N : ℕ) (a : ℕ → ℂ) :
    (volume.restrict (Set.Ioc (-10 : ℝ) 10)).real
        {t : ℝ | 2 ≤ ‖dirichletPolynomial N a t‖} ≤
      ((20+4*(N : ℝ)*(1+Real.log N))*coefficientEnergy (Finset.Icc 1 N) a)/4 := by
  convert! dirichlet_large_values_measure_le N a
    (by norm_num : (-10 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) < 2) using 1; norm_num

/-- The long-interval mean is the exact energy, including arbitrary complex coefficients. -/
theorem layer4_mean_limit_consumer (N : ℕ) (a : ℕ → ℂ) :
    Tendsto (fun T : ℝ => (∫ t : ℝ in 0..T, ‖dirichletPolynomial N a t‖^2)/T)
      atTop (𝓝 (∑ n ∈ Finset.Icc 1 N, ‖a n‖^2)) :=
  tendsto_dirichletPolynomial_mean_square N a

/-- The rational near-one cutoff uses a fixed compact count, rather than a height-dependent one. -/
theorem layer4_near_one_count_consumer :
    Zeta.zeroDensityCount (1-1/(4000000*Real.log 10)) 10 ≤ Zeta.zeroCount 3 :=
  Zeta.zeroDensityCount_rational_near_one (by norm_num)

/-- Even a high logarithmic loss can be absorbed uniformly into a small fixed T-power. -/
theorem layer4_log_loss_consumer : ∃ D > 0, ∀ T : ℝ, 2 ≤ T →
    (Real.log T)^44 ≤ D*T^((1 : ℝ)/100) :=
  Zeta.exists_log_pow_le_rpow 44 (by norm_num)

/-- Exponent weakening consumes a hypothesis and does not assert the density hypothesis. -/
theorem layer4_density_weaken_consumer (h : Zeta.HasZeroDensityEstimate 2) :
    Zeta.HasZeroDensityEstimate (12/5) := h.mono (by norm_num)


/-- The finite large sieve works with arbitrary complex coefficients at a negative shift. -/
theorem layer4_additive_sieve_shift_consumer (a : Fin 3 → ℂ) :
    (∑ q ∈ Finset.Icc 1 2, ∑ h ∈ LargeSieve.reducedNumerators q,
      ‖LargeSieve.additiveSieveSum a (-17) q h‖^2) ≤ 7*(∑ n, ‖a n‖^2) := by
  convert! LargeSieve.additive_large_sieve 3 2 (-17) a using 1; norm_num

/-- Adjacent unit sampling intervals may meet at an endpoint without being counted twice. -/
theorem layer4_touching_samples_consumer (N : ℕ) (a : ℕ → ℂ) :
    (∑ i : Fin 2, ‖dirichletPolynomial N a (i.val : ℝ)‖^2) ≤
      (2+(Real.log N)^2)*(2+4*(N : ℝ)*(1+Real.log N))*
        coefficientEnergy (Finset.Icc 1 N) a := by
  have h := sum_dirichletPolynomial_samples_le (Finset.univ : Finset (Fin 2))
    (fun i => (i.val : ℝ)) N a (δ := 1) (L := 0) (U := 2) (by norm_num) (by norm_num)
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi j hj hij; fin_cases i <;> fin_cases j <;> norm_num at *)
  convert! h using 1; norm_num

/-- No positive large sample can come from the zero polynomial. -/
theorem layer4_zero_large_samples_consumer {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (a : ℕ → ℂ) {δ L U V : ℝ} (hδ : 0 < δ) (hLU : L ≤ U) (hV : 0 < V)
    (hinside : ∀ i ∈ s, L ≤ t i ∧ t i+δ ≤ U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |t i-t j|)
    (hlarge : ∀ i ∈ s, V ≤ ‖dirichletPolynomial 0 a (t i)‖) : s = ∅ := by
  have h := dirichlet_large_sample_card_le s t 0 a hδ hLU hV hinside hsep hlarge
  simp only [coefficientEnergy, Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1),
    Finset.sum_empty, mul_zero, zero_div] at h
  apply Finset.card_eq_zero.1
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)

/-- The n=1 term has derivative zero, with no nonvanishing assumption on its coefficient. -/
theorem layer4_constant_derivative_consumer (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (dirichletPolynomial 1 a) 0 t := by
  convert! dirichletPolynomial_hasDerivAt 1 a t using 1
  simp [dirichletPolynomial, exponentialSum, dirichletDerivativeCoefficients]

/-- Phase normalization agrees at a half-turn: n=1, x=1/2 yields -1. -/
theorem layer4_phase_normalization_consumer :
    realPhase (2*Real.pi*(1/2)) 1 = (-1 : ℂ) := by
  rw [show (2 : ℝ)*Real.pi*(1/2) = Real.pi by ring]
  norm_num [realPhase, Complex.exp_ofReal_mul_I]


/-- Coincident ordinates cluster into one representative while their natural weights are retained. -/
theorem layer4_weighted_cluster_consumer : ∃ r : Finset (Fin 2), r.card = 1 ∧
    (14 : ℝ) ≤ 28*(r.card : ℝ) := by
  have hlocal (t : ℝ) :
      ((∑ i ∈ (Finset.univ : Finset (Fin 2)).filter (fun _i => |(0 : ℝ)-t| ≤ 1/2),
        (7 : ℕ) : ℕ) : ℝ) ≤ 14 := by
    by_cases ht : |t| ≤ 1/2
    · norm_num [ht,abs_neg]
    · norm_num [ht,abs_neg]
  obtain ⟨r,_hrs,hsep,hcount⟩ := exists_weighted_separated_representatives
    (Finset.univ : Finset (Fin 2)) (fun _ => (0 : ℝ)) (fun _ => 7) hlocal
  have hone : r.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro i hi j hj
    by_contra hne
    have h := hsep i hi j hj hne
    norm_num at h
  norm_num at hcount
  have hpos : 1 ≤ r.card := by
    by_contra h
    have he : r.card = 0 := by omega
    rw [he] at hcount
    norm_num at hcount
  exact ⟨r,by omega,hcount⟩

/-- A zero-length positive-threshold detector forces the entire weighted density count to vanish. -/
theorem layer4_zero_detector_consumer (σ : ℝ) {T : ℝ} (hT : 7 ≤ T)
    {V : ℝ} (hV : 0 < V)
    (hdetect : ∀ ρ : ℂ, ρ ∈ Zeta.zerosRightOf σ T →
      V ≤ ‖dirichletPolynomial 0 (fun _ => 1) ρ.im‖) : Zeta.zeroDensityCount σ T = 0 := by
  have h := Zeta.zeroDensityCount_le_of_dirichlet_detector σ hT 0 (fun _ => 1) hV hdetect
  simp only [coefficientEnergy, Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1),
    Finset.sum_empty, mul_zero, zero_div] at h
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)

/-- The sharp theorem also controls reversed intervals and keeps its exact constant. -/
theorem layer4_sharp_reversed_interval_consumer :
    |(∫ t : ℝ in (10 : ℝ)..(-10 : ℝ),
      ‖dirichletPolynomial 2 (fun _ => 1) t‖^2)+40| ≤ 8*Real.pi := by
  have h := abs_integral_dirichletPolynomial_sub_diagonal_le_linear 2 (fun _ => 1) 10 (-10)
  norm_num [coefficientEnergy,Finset.sum_Icc_succ_top] at h
  convert! h using 1
  ring

/-- Optimized sampling still permits touching unit sampling intervals. -/
theorem layer4_sharp_touching_samples_consumer :
    (∑ i : Fin 2, ‖dirichletPolynomial 2 (fun _ => 1) (i.val : ℝ)‖^2) ≤
      (1+2*Real.log 2)*(2+4*Real.pi)*2 := by
  have h := sum_dirichletPolynomial_samples_le_linear_log Finset.univ
    (fun i : Fin 2 => (i.val : ℝ)) 2 (fun _ => 1) (by norm_num)
    (δ := 1) (L := 0) (U := 2) (by norm_num) (by norm_num)
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi j hj hij; fin_cases i <;> fin_cases j <;> norm_num at *)
  norm_num [coefficientEnergy,Finset.sum_Icc_succ_top] at h
  rw [show (2 : ℝ)+2*Real.pi*2 = 2+4*Real.pi by ring] at h
  simpa [Fin.sum_univ_two] using! h

/-- Zero energy cannot detect any counted zero at a positive threshold. -/
theorem layer4_sharp_zero_energy_detector_consumer (σ : ℝ) {T : ℝ} (hT : 7 ≤ T)
    (hdetect : ∀ ρ : ℂ, ρ ∈ Zeta.zerosRightOf σ T →
      1 ≤ ‖dirichletPolynomial 2 (fun _ => 0) ρ.im‖) :
    Zeta.zeroDensityCount σ T = 0 := by
  have h := Zeta.zeroDensityCount_le_of_dirichlet_detector_linear_log σ hT 2
    (fun _ => 0) (by norm_num) (by norm_num : (0 : ℝ) < 1) hdetect
  simp only [coefficientEnergy,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero,mul_zero,zero_div] at h
  exact_mod_cast le_antisymm h (Nat.cast_nonneg (Zeta.zeroDensityCount σ T) :
    (0 : ℝ) ≤ Zeta.zeroDensityCount σ T)

/-- A minimal nontrivial mollifier has a surviving upper endpoint coefficient. -/
theorem layer4_mollifier_endpoint_consumer (s : ℂ) :
    Detector.detectorPolynomial 2 2 s = -(4 : ℂ)^(-s) := by
  have h := Detector.finite_mollifier_identity (X := 2) (N := 2) (by norm_num) (by norm_num) s
  have hm : Detector.finiteSeries (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 2 s =
      1-(2 : ℂ)^(-s) := by
    norm_num [Detector.finiteSeries,Finset.sum_Icc_succ_top,
      ArithmeticFunction.intCoe_apply,ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    ring
  have hz : Detector.finiteSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) 2 s =
      1+(2 : ℂ)^(-s) := by
    rw [Detector.finiteSeries_zeta_eq]
    norm_num [Finset.sum_Icc_succ_top]
  rw [hm,hz] at h
  have hp : (2 : ℂ)^(-s)*(2 : ℂ)^(-s) = (4 : ℂ)^(-s) := by
    convert! (Complex.natCast_mul_natCast_cpow 2 2 (-s)).symm using 1
    norm_num
  linear_combination -h-hp

/-- The finite Euler formula at cutoff one agrees with the earlier centered formula. -/
theorem layer4_euler_cutoff_one_consumer {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1/(s-1)+(1/2 : ℂ)-s*Zeta.zetaEulerTail 1 s := by
  have h := Zeta.riemannZeta_eq_finite_euler (N := 1) (by norm_num) hs hs1
  norm_num at h
  convert! h using 1
  ring

/-- Actual counted zeros trigger the detector alternative through the public interface. -/
theorem layer4_actual_zero_detector_consumer {H : ℕ} (hH : 1 ≤ H) {σ : ℝ}
    (hσ : 1/2 ≤ σ) {ρ : ℂ} (hρ : ρ ∈ Zeta.zerosRightOf σ H) :
    3/8 ≤ ‖Detector.detectorPolynomial 2 (Detector.zetaDetectorLength H 2) ρ‖ ∨
      3/8 ≤ ‖Detector.poleCompensation 2 (Detector.zetaDetectorLength H 2) ρ‖ := by
  have hρ1 : ρ ≠ 1 := by
    intro he
    have hh := hρ.1.1.2.2
    simp only [he,Complex.one_re,lt_self_iff_false] at hh
  exact Detector.actual_zero_detector_alternative hH (by norm_num) hρ.1.1.1 hρ1
    (hσ.trans hρ.2) hρ.1.1.2.2.le (by rw [abs_of_pos hρ.1.2.1]; exact hρ.1.2.2)

/-- Two distinct real parts, including both strip boundaries, are permitted. -/
theorem layer4_varying_real_parts_consumer (a : ℕ → ℂ) :
    (∑ i : Fin 2, ‖complexDirichletPolynomial 2 a
      (((if i = 0 then (1/2 : ℝ) else 1) : ℂ)+(i.val : ℂ)*Complex.I)‖^2) ≤
      (2+(Real.log 2)^2)*(1+2*Real.log 2)*(2+4*Real.pi)*
        coefficientEnergy (Finset.Icc 1 2) (verticalCoefficients a (1/2)) := by
  have h := sum_complexDirichletPolynomial_samples_le Finset.univ
    (fun i : Fin 2 => (i.val : ℝ)) (fun i : Fin 2 => if i = 0 then (1/2 : ℝ) else 1)
    2 a (by norm_num) (δ := 1) (L := 0) (U := 2) (σ := 1/2) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi j hj hij; fin_cases i <;> fin_cases j <;> norm_num at *)
  norm_num only [inv_one,sub_zero,Complex.ofReal_natCast] at h
  rw [show (2 : ℝ)+2*Real.pi*2 = 2+4*Real.pi by ring] at h
  exact h

/-- The Möbius-energy theorem also handles the empty polynomial at the critical line. -/
theorem layer4_empty_mollifier_energy_consumer :
    coefficientEnergy (Finset.Icc 1 0)
      (verticalCoefficients (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (1/2)) ≤ 1 := by
  simpa only [Nat.cast_zero,Real.log_zero,add_zero] using
    Detector.mollifier_vertical_energy_le 0 (by norm_num : (1/2 : ℝ) ≤ 1/2)

/-- The full density bound restores multiplicities without any detector hypothesis. -/
theorem layer4_actual_density_consumer {H : ℕ} (hH : 7 ≤ H) :
    (Zeta.zeroDensityCount (3/4) H : ℝ) ≤ (Zeta.zeroCount 1 : ℝ)+
      2*Zeta.densitySelectionConstant*Real.log H*Detector.actualDetectorSampleBound H 2 (3/4) :=
  Zeta.zeroDensityCount_le_actual_detector hH (by norm_num) (by norm_num) (by norm_num)

/-- Absence of high zeros retains the low-height multiplicity contribution. -/
theorem layer4_low_height_retained_consumer (σ : ℝ) {T : ℝ} (hT : 7 ≤ T)
    (hnoHigh : ∀ ρ : ℂ, ρ ∈ Zeta.zerosRightOf σ T → ρ.im < 1) :
    Zeta.zeroDensityCount σ T ≤ Zeta.zeroCount 1 := by
  have h := Zeta.zeroDensityCount_le_of_high_sample_bound σ (B := 0) hT (by
    intro S hS hheight _hsep
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro ρ hρ
      exact (not_le_of_gt (hnoHigh ρ (hS ρ hρ))) (hheight ρ hρ)
    simp [he])
  simp only [mul_zero,add_zero] at h
  exact_mod_cast h

/-- Removing the two completed poles retains finite nonzero endpoint values. -/
theorem layer4_xi_pole_values_consumer : Zeta.zetaXi 0 = 1 ∧ Zeta.zetaXi 1 = 1 := by
  simp

/-- Purely imaginary Gamma shifts incur no base-height power. -/
theorem layer4_gamma_vertical_shift_consumer (t u : ℝ) :
    ‖Complex.Gammaℝ ((1/2 : ℂ)+(t+u : ℝ)*Complex.I)/
      Complex.Gammaℝ ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖ ≤
        Real.exp ((59+|Real.eulerMascheroniConstant|)*(1+|u|)) := by
  have h := GammaBounds.sharp_gammaReal_shift
    ((1/2 : ℂ)+(t : ℂ)*Complex.I) ((u : ℂ)*Complex.I)
    (by norm_num) (by norm_num) (by simp) (by simp)
  have he : (1/2 : ℂ)+(t : ℂ)*Complex.I+(u : ℂ)*Complex.I =
      (1/2 : ℂ)+(t+u : ℝ)*Complex.I := by push_cast; ring
  rw [he] at h
  simpa using h

/-- The normalized xi kernel is exactly one at zero shift on the critical line. -/
theorem layer4_xi_kernel_zero_shift_consumer (t : ℝ) :
    Zeta.xiSquareKernelWeight ((1/2 : ℂ)+(t : ℂ)*Complex.I) 0 = 1 := by
  let s : ℂ := (1/2 : ℂ)+(t : ℂ)*Complex.I
  have hs : s.re = 1/2 := by simp [s]
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hs1 : s-1 ≠ 0 := by
    intro he
    have hh := sub_eq_zero.1 he
    simp [hh] at hs
  have hg : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hs]; norm_num)
  change Zeta.xiSquareKernelWeight s 0 = 1
  simp [Zeta.xiSquareKernelWeight,GammaBounds.gammaSquareGaussianWeight,
    mul_ne_zero hs0 hs1,hg]

/-- The residue formula includes the removed completed pole s=0. -/
theorem layer4_xi_rectangle_pole_consumer :
    Zeta.xiRectangleIntegral (Zeta.xiSquareContour 0) (-1) 1 (-2) 2 =
      2*(Real.pi : ℂ)*Complex.I := by
  simpa using Zeta.xiSquareGaussian_rectangle 0 (-1) 1 (-2) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At the real critical point reflection makes the two contours equal. -/
theorem layer4_xi_real_center_consumer :
    Zeta.zetaXi (1/2)^2 = 2*Zeta.xiSquareIntegral (1/2) := by
  have h := Zeta.zetaXi_square_equation (1/2) (by norm_num)
  norm_num at h ⊢
  linear_combination h

/-- The fourth-power reduction holds at every positive or negative ordinate. -/
theorem layer4_zeta_fourth_reduction_consumer (t : ℝ) :
    ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4 ≤
      4*‖Zeta.xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2 :=
  Zeta.riemannZeta_fourth_le_smoothed _ (by simp)

/-- Entire xi conjugation includes both removed poles. -/
theorem layer4_xi_conjugation_endpoints_consumer :
    Zeta.zetaXi (starRingEnd ℂ 0) = starRingEnd ℂ (Zeta.zetaXi 0) ∧
    Zeta.zetaXi (starRingEnd ℂ 1) = starRingEnd ℂ (Zeta.zetaXi 1) :=
  ⟨Zeta.zetaXi_conj 0,Zeta.zetaXi_conj 1⟩

/-- The harmonic divisor energy includes the empty cutoff. -/
theorem layer4_divisor_energy_zero_consumer :
    (∑ n ∈ Finset.Icc 1 (0 : ℕ), (n.divisors.card : ℝ)^2/n) ≤ 1 := by
  simp

/-- The smallest nonempty head has exactly unit coefficient energy. -/
theorem layer4_divisor_energy_one_consumer :
    (∑ n ∈ Finset.Icc 1 1,
      ‖verticalCoefficients Zeta.zetaSquareCoefficient (1/2 : ℝ) n‖^2) = 1 := by
  norm_num [verticalCoefficients,Zeta.zetaSquareCoefficient]

/-- Translation does not alter the coefficient energy or add an ordinate loss. -/
theorem layer4_translated_subset_mean_consumer (a : ℕ → ℂ) (u T : ℝ) (hT : 0 ≤ T) :
    (∫ t in Set.Icc (-T) T, ‖Moment.subsetPolynomial {1} a (t+u)‖^2) ≤
      (2*T+2*Real.pi)*‖a 1‖^2 := by
  have h := Moment.subsetPolynomial_shifted_mean {1} a 1 (by simp) T u hT
  simpa [coefficientEnergy] using h

/-- The n=0 term is exactly zero, including before the series limit. -/
theorem layer4_smoothed_zero_term_consumer (t : ℝ) :
    Zeta.xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*Complex.I) 0 = 0 := by simp

/-- The moment theorem includes its smallest permitted height. -/
theorem layer4_fourth_moment_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧
      (∫ t : ℝ in 0..2, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ≤
        C*2*(Real.log 2)^6 := by
  obtain ⟨C,hC,h⟩ := Zeta.zeta_fourth_moment_positive_log_six
  exact ⟨C,hC,h 2 (by norm_num)⟩

/-- The sharp fourth-log estimate applies at the first allowed height. -/
theorem layer4_sharp_fourth_moment_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧
      (∫ t : ℝ in 0..2, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ≤
        C*2*(Real.log 2)^4 := by
  obtain ⟨C,hC,h⟩ := Zeta.zeta_fourth_moment_log_four
  exact ⟨C,hC,h 2 (by norm_num)⟩

/-- Moving the positive Mellin line preserves the scalar pole contribution. -/
theorem layer4_gaussian_pole_width_consumer (c d x : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Zeta.gaussianPoleCoefficient c x = Zeta.gaussianPoleCoefficient d x := by
  unfold Zeta.gaussianPoleCoefficient
  rw [Zeta.gaussian_pole_line_eq c x hc, Zeta.gaussian_pole_line_eq d x hd]

/-- A concrete height exponent follows without any density hypothesis. -/
theorem layer4_fourth_moment_exponent_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ≤ C*T^(5/4 : ℝ) := by
  have h := Zeta.zeta_fourth_moment_epsilon (1/4) (by norm_num)
  norm_num at h
  exact h

/-- At block length one, the log-free sampling estimate keeps the term at 2. -/
theorem layer4_dyadic_variable_one_term_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℝ) (β : ℝ → ℝ) (a : ℂ) (T σ : ℝ),
      1 ≤ T → 0 ≤ σ →
      (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, β t ∈ Set.Icc σ 1) →
      (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t-u|) →
      (∑ t ∈ S, ‖a*(2 : ℂ)^(-((β t : ℂ)+(t : ℂ)*Complex.I))‖^2) ≤
        C*(T+1)*‖a*(2 : ℂ)^(-(σ : ℂ))‖^2 := by
  obtain ⟨C,hC,h⟩ := Moment.dyadic_variable_line_samples
  refine ⟨C,hC,?_⟩
  intro S β a T σ hT hσ ht hβ hs
  have hb := h S id β 1 (fun _ => a) T σ (by norm_num) hT hσ ht hβ hs
  have hI : Finset.Ioc (1 : ℕ) (2*1) = {2} := by decide
  simpa only [hI, Finset.sum_singleton, coefficientEnergy, verticalCoefficients,
    id_eq, Nat.cast_one, Nat.cast_ofNat] using hb

/-- The full count at the critical-line endpoint, including height two. -/
theorem layer4_ingham_log_seven_critical_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (1/2 : ℝ) T : ℝ) ≤ C*T*(Real.log T)^7 := by
  obtain ⟨C,hC,hb⟩ := Zeta.ingham_density_log_seven
  refine ⟨C,hC,?_⟩
  intro T hT
  have h := hb (1/2) (by norm_num : (1/2 : ℝ) ∈ Set.Icc (1/2 : ℝ) 1) T hT
  norm_num [Moment.balancedDensityExponent, Real.rpow_one] at h
  exact h

/-- The sixth-log count includes the upper endpoint of a fixed strip. -/
theorem layer4_ingham_log_six_three_quarters_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (3/4 : ℝ) T : ℝ) ≤ C*T^(3/5 : ℝ)*(Real.log T)^6 := by
  obtain ⟨C,hC,hb⟩ := Zeta.ingham_density_log_six_away_one (3/4) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  have h := hb (3/4) (by norm_num : (3/4 : ℝ) ∈ Set.Icc (1/2 : ℝ) (3/4)) T hT
  norm_num [Moment.balancedDensityExponent] at h
  exact h

/-- The five-log estimate also reaches an upper cutoff above 3/4. -/
theorem layer4_ingham_log_five_seven_eighths_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (7/8 : ℝ) T : ℝ) ≤ C*T^(1/3 : ℝ)*(Real.log T)^5 := by
  obtain ⟨C,hC,hb⟩ := Zeta.ingham_density_log_five_away_one (7/8) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  have h := hb (7/8) (by norm_num : (7/8 : ℝ) ∈ Set.Icc (1/2 : ℝ) (7/8)) T hT
  norm_num [Moment.balancedDensityExponent] at h
  exact h

/-- A fixed inner strip includes the endpoint where Ingham's exponent is 1/2. -/
theorem layer4_ingham_log_four_four_fifths_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (4/5 : ℝ) T : ℝ) ≤ C*T^(1/2 : ℝ)*(Real.log T)^4 := by
  obtain ⟨C,hC,hb⟩ := Zeta.ingham_density_log_four_middle (3/4) (4/5) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  have h := hb (4/5) (by norm_num : (4/5 : ℝ) ∈ Set.Icc (3/4 : ℝ) (4/5)) T hT
  norm_num [Moment.balancedDensityExponent] at h
  exact h

/-- The sharp whole-line weighted bound has actual integrability at T=2. -/
theorem layer4_sharp_weighted_fourth_moment_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧
      Integrable (fun v : ℝ => Moment.momentHeightWeight 2 v*
        ‖riemannZeta ((1/2 : ℂ)+(v : ℂ)*Complex.I)‖^4) ∧
      (∫ v : ℝ, Moment.momentHeightWeight 2 v*
        ‖riemannZeta ((1/2 : ℂ)+(v : ℂ)*Complex.I)‖^4) ≤ C*2*(Real.log 2)^4 := by
  obtain ⟨C,hC,hb⟩ := Moment.weighted_zeta_fourth_moment_log_four
  exact ⟨C,hC,hb 2 le_rfl⟩

/-- The Jensen bound applies to a disk reaching into the critical strip. -/
theorem layer4_mollified_jensen_disk_consumer (X : ℕ) (hX : 1 ≤ X)
    (T : ℝ) (hT : 4 ≤ T) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ Metric.closedBall (4+(T : ℂ)*Complex.I) (7/2)) :
    (∑ z ∈ S, (Zeta.zeroMultiplicity z : ℝ)) ≤
      (Real.circleAverage (fun z => ‖Detector.mollifiedError X z‖^2)
        (4+(T : ℂ)*Complex.I) (15/4)+Real.log 2)/Real.log (15/14) := by
  have hPole : (1 : ℂ) ∉ Metric.closedBall (4+(T : ℂ)*Complex.I) (15/4) := by
    intro h
    have hn : ‖(1 : ℂ)-(4+(T : ℂ)*Complex.I)‖ ≤ 15/4 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using h
    have hi := (Complex.abs_im_le_norm ((1 : ℂ)-(4+(T : ℂ)*Complex.I))).trans hn
    have he : ((1 : ℂ)-(4+(T : ℂ)*Complex.I)).im = -T := by simp [Complex.mul_im]
    rw [he,abs_neg] at hi
    linarith [le_abs_self T]
  have h := Zeta.sum_zeta_multiplicity_le_mollified_circle X hX
    (4+(T : ℂ)*Complex.I) (by simp) (7/2) (15/4) (by norm_num) (by norm_num) hPole S hS
  norm_num at h ⊢
  exact h

/-- The height increment at real part 19/20 uses the full analytic count. -/
theorem layer4_mollified_vertical_density_consumer (X : ℕ) (hX : 1 ≤ X)
    {U V M : ℝ} (hU : 3/10 < U) (hUV : U ≤ V)
    (hscale : 968 ≤ (X : ℝ)^(1/20 : ℝ))
    (hM : ∀ a ∈ Set.Icc (17/20 : ℝ) (27/20),
      (∫ t in Set.Icc (U-3/10) (V+3/10),
        ‖Detector.mollifiedError X ((a : ℂ)+(t : ℂ)*Complex.I)‖^2) ≤ M) :
    (Zeta.zeroDensityCount (19/20) V : ℝ) ≤ (Zeta.zeroDensityCount (19/20) U : ℝ) +
      (M + (4/3 : ℝ)*(V-U+1/10)*((X : ℝ)^(-(1/20) : ℝ)*484)^2) /
        ((1/10)*Real.log (5/4)) := by
  have h := Zeta.zeroDensityCount_le_mollified_vertical_near_one X hX (δ := 1/20)
    (U := U) (V := V) (M := M)
  norm_num at h
  exact h hU hUV hscale (fun a ha hb => hM a ⟨ha, hb⟩)

/-- The finite-energy estimate permits a center offset smaller than the target gap. -/
theorem layer4_mollified_finite_energy_density_consumer {X N : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N)
    {U V : ℝ} (hU : 7/40 < U) (hUV : U ≤ V)
    (hscale : 3528 ≤ (X : ℝ)^(1/40 : ℝ)) :
    (Zeta.zeroDensityCount (19/20) V : ℝ) ≤ (Zeta.zeroDensityCount (19/20) U : ℝ) +
      (Detector.mollifiedVerticalBound X N (9/10) (6/5) (U-7/40) (V+7/40) +
        (4/3 : ℝ)*(V-U+1/20)*((X : ℝ)^(-(1/40) : ℝ)*1764)^2) /
          ((1/20)*Real.log (6/5)) := by
  have h := Zeta.zeroDensityCount_le_mollified_finite_energy_offset hX hXN
    (δ := 1/20) (η := 1/40) (U := U) (V := V) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h hU hUV hscale

/-- A smooth detector has an empty tail once its cutoff is below the mollifier length. -/
theorem layer4_weighted_smoothed_empty_tail_consumer (X : ℕ) (hX : 1 ≤ X) (a u : ℝ) :
    (∫ t in Set.Icc (u-1) (u+1),
      ‖Detector.Smooth.detectorTail X ((a : ℂ)+(t : ℂ)*Complex.I) 1‖^2) = 0 := by
  obtain ⟨C,_,hbound⟩ := Detector.Smooth.integral_detectorTail_norm_sq_le_weighted
  have h := hbound X 1 (by norm_num) a 1 u le_rfl
  have hempty : Finset.Ioc X ⌊(1 : ℝ)⌋₊ = ∅ := by
    apply Finset.Ioc_eq_empty_of_le
    simpa using hX
  rw [hempty, Finset.sum_empty, mul_zero] at h
  exact le_antisymm h (integral_nonneg fun _ => sq_nonneg _)

/-- The compact second moment includes the right-hand endpoint of the enlarged strip. -/
theorem layer4_smoothed_mollified_right_endpoint_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 16 ≤ T → ∃ X : ℕ, 1 ≤ X ∧ T ≤ X ∧ (X : ℝ) ≤ 2*T ∧
      (∫ t in Set.Icc (T/2) T,
        ‖Detector.mollifiedError X (((7/6 : ℝ) : ℂ)+(t : ℂ)*Complex.I)‖^2) ≤ C*(Real.log T)^4 := by
  obtain ⟨C,hC,hb⟩ := Moment.smoothed_mollifiedError_shell_ingham_power
  refine ⟨C,hC,?_⟩
  intro T hT
  obtain ⟨X,hX,hXT,hXT',hh⟩ := hb T hT
  refine ⟨X,hX,hXT,hXT',?_⟩
  have h := hh 1 (7/6) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
  simpa [Moment.balancedDensityExponent] using h

/-- A single fifth-log density constant covers both closed real endpoints at height two. -/
theorem layer4_uniform_log_five_ingham_endpoints_consumer :
    ∃ C : ℝ, 0 < C ∧
      (Zeta.zeroDensityCount (1/2) 2 : ℝ) ≤ 2*C*(Real.log 2)^5 ∧
      (Zeta.zeroDensityCount 1 2 : ℝ) ≤ C*(Real.log 2)^5 := by
  obtain ⟨C,hC,h⟩ := Zeta.ingham_density_log_five
  refine ⟨C,hC,?_,?_⟩
  · have hb := h (1/2) ⟨le_rfl,by norm_num⟩ 2 le_rfl
    norm_num [Moment.balancedDensityExponent] at hb
    simpa only [mul_comm C (2 : ℝ)] using hb
  · have hb := h 1 ⟨by norm_num,le_rfl⟩ 2 le_rfl
    simpa [Moment.balancedDensityExponent] using hb

/-- The extended window supplies one mollifier on lines beyond the compact shift. -/
theorem layer4_two_thirds_right_half_plane_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 16 ≤ T →
      ∃ X : ℕ, 1 ≤ X ∧ T ≤ X ∧ (X : ℝ) ≤ 2*T ∧ ∀ a : ℝ, 1 ≤ a →
        (∫ t in Set.Icc ((1/2 : ℝ)*T^(2/3 : ℝ)) T,
          ‖Detector.mollifiedError X ((a : ℂ)+(t : ℂ)*Complex.I)‖^2) ≤ C*(Real.log T)^4 := by
  obtain ⟨C,hC,h⟩ := Moment.mollifiedError_two_thirds_window_log_four
  refine ⟨C,hC,?_⟩
  intro T hT
  obtain ⟨X,hX,hTX,hXT,hb⟩ := h T hT
  refine ⟨X,hX,hTX,hXT,?_⟩
  intro a ha
  simpa using hb 1 a (by norm_num) le_rfl ha

/-- One Weyl constant bounds both signs at the smallest covered height. -/
theorem layer4_zeta_weyl_two_signed_endpoints_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| = 2 →
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖ ≤ C*(2 : ℝ)^(1/6 : ℝ)*(1+Real.log 2) := by
  obtain ⟨C,hC,h⟩ := Zeta.riemannZeta_critical_weyl_bound
  refine ⟨C,hC,?_⟩
  intro t ht
  simpa only [ht] using h t (ge_of_eq ht)

/-- The critical block estimate includes the largest permitted lower endpoint. -/
theorem layer4_weyl_maximum_block_endpoint_consumer :
    ∃ C : ℝ, 0 < C ∧
      ‖∑ n ∈ Finset.Ioc (8 : ℕ) 16,
        (n : ℂ)^(-((1/2 : ℂ)+(2 : ℂ)*Complex.I))‖ ≤ C*(2 : ℝ)^(1/6 : ℝ) := by
  obtain ⟨C,hC,h⟩ := Oscillation.critical_block_weyl_through_square
  refine ⟨C,hC,?_⟩
  simpa only [Complex.ofReal_ofNat] using
    h 2 (by norm_num) 8 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The strip bound restores the logarithmic edge at real part one and the
square-root exponent at real part zero with the same constant. -/
theorem layer4_zeta_weyl_closed_strip_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
      ‖riemannZeta ((t : ℂ)*Complex.I)‖ ≤ C*|t|^(1/2 : ℝ)*(1+Real.log |t|) ∧
      ‖riemannZeta (1+(t : ℂ)*Complex.I)‖ ≤ C*(1+Real.log |t|) := by
  obtain ⟨C,hC,h⟩ := Zeta.riemannZeta_weyl_full_strip
  refine ⟨C,hC,?_⟩
  intro t ht
  constructor
  · have hh := h 0 (by norm_num [Set.mem_Icc]) t ht
    have he : max ((1-(0 : ℝ))/3) (1/2-2*0/3) = 1/2 := by norm_num
    rw [he] at hh
    simpa only [Complex.ofReal_zero,zero_add] using hh
  · have hh := h 1 (by norm_num [Set.mem_Icc]) t ht
    have he : max ((1-(1 : ℝ))/3) (1/2-2*1/3) = 0 := by norm_num
    rw [he] at hh
    simpa only [Real.rpow_zero,mul_one,Complex.ofReal_one] using hh

/-- First differentiation on the critical line retains the Weyl exponent
and adds exactly one logarithmic factor. -/
theorem layer4_zeta_weyl_first_derivative_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 ≤ |t| →
      ‖deriv riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖ ≤
        C*|t|^(1/6 : ℝ)*(1+Real.log |t|)^2 := by
  obtain ⟨C,hC,h⟩ := Zeta.riemannZeta_critical_iteratedDeriv_weyl
  refine ⟨8*C,by positivity,?_⟩
  intro t ht
  have hh := h t ht 1
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, mul_one, pow_one] at hh
  exact hh.trans_eq (by ring)

/-- The proved asymptotic gives a literal eventual lower bound for the second moment. -/
theorem layer4_zeta_second_moment_eventually_ge_consumer :
    ∀ᶠ T : ℝ in atTop, (1/2 : ℝ)*T*Real.log T ≤
      ∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2 := by
  have h := (tendsto_order.mp Zeta.zeta_second_moment_tendsto_one).1 (1/2) (by norm_num)
  filter_upwards [h,eventually_ge_atTop (2 : ℝ)] with T hT h₂
  have hs : 0 < T*Real.log T := mul_pos (by linarith) (Real.log_pos (by linarith))
  have hh := ((lt_div_iff₀ hs).1 hT).le
  simpa only [mul_assoc] using hh

/-- The linear Euler cutoff includes both boundaries at height two. -/
theorem layer4_zeta_linear_euler_cutoff_endpoints_consumer :
    ∀ N : ℕ, N = 2 ∨ N = 8 →
      ‖riemannZeta ((1/2 : ℂ)+(2 : ℂ)*Complex.I)-
        ∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-((1/2 : ℂ)+(2 : ℂ)*Complex.I))‖ ≤
        4+72*Real.pi := by
  intro N hN
  obtain rfl | rfl := hN <;>
    simpa only [Complex.ofReal_ofNat] using
      Zeta.zeta_critical_finite_euler_linear_error _ 2 (by norm_num) (by norm_num) (by norm_num)

/-- The sharp finite Euler bound includes a zero ordinate at the unit cutoff. -/
theorem layer4_zeta_finite_euler_unit_cutoff_consumer :
    ∃ C : ℝ, 0 < C ∧ ‖riemannZeta (1/2) + 1‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := Zeta.norm_riemannZeta_sub_finite_euler_le_cutoff_power
  refine ⟨C,hC,?_⟩
  have hb := h 1 le_rfl (1/2) (by norm_num [Complex.div_re])
    (by norm_num [Complex.div_re]) (by norm_num) (by norm_num [Complex.div_im])
  norm_num [Finset.Icc_self] at hb ⊢
  convert hb using 2
  ring

/-- The compact smoothing weight vanishes exactly at its support endpoint. -/
theorem layer4_compact_weight_endpoint_consumer :
    Detector.Smooth.detectorWeight 1 = 0 ∧ Detector.Smooth.detectorWeight 2 = 0 :=
  ⟨Detector.Smooth.detectorWeight_zero 1 le_rfl,
    Detector.Smooth.detectorWeight_zero 2 (by norm_num)⟩

/-- The first nontrivial smoothing cutoff retains its exact main coefficient. -/
theorem layer4_compact_head_consumer (s : ℂ) :
    Detector.Smooth.detectorMean 4 s 4 = 9/32 := by
  rw [Detector.Smooth.detectorMean_split 4 (by norm_num) s 4 (by norm_num)]
  have he : (Finset.Icc 1 4).filter (fun n : ℕ => 4 < n) = ∅ := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false]
    omega
  norm_num [Detector.Smooth.detectorWeight]
  rw [he,Finset.sum_empty]

/-- Cutoff one has empty smoothed support, even with a nonempty Mobius head. -/
theorem layer4_compact_cutoff_one_consumer (X : ℕ) (s : ℂ) :
    Detector.Smooth.detectorMean X s 1 = 0 := by
  simp [Detector.Smooth.detectorMean,Detector.Smooth.detectorWeight]

/-- The initial contour formula holds on Re(s)=0, including the empty mollifier. -/
theorem layer4_compact_initial_contour_consumer (Y : ℝ) (hY : 0 < Y) :
    Detector.Smooth.detectorMean 0 0 Y = ((1/(2*Real.pi) : ℝ) : ℂ)*
      ∫ t : ℝ, riemannZeta (2+(t : ℂ)*Complex.I)*
        Detector.finiteSeries (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 0
          (2+(t : ℂ)*Complex.I)*
        (Y : ℂ)^(2+(t : ℂ)*Complex.I)*Detector.Smooth.detectorKernel (2+(t : ℂ)*Complex.I) := by
  simpa using Detector.Smooth.detectorMean_eq_integral 0 0 (by simp) Y hY

/-- The critical-side kernel bound includes the extreme shift delta=1/2. -/
theorem layer4_compact_left_endpoint_consumer (u : ℝ) :
    ‖Detector.Smooth.detectorKernel ((-(1/2 : ℝ) : ℂ)+(u : ℂ)*Complex.I)‖ ≤
      32*(1+|u|)^(-(3 : ℝ)) := by
  convert! Detector.Smooth.detectorKernel_left_bound (1/2) u (by norm_num) le_rfl using 1; norm_num

/-- Empty Mobius truncation has no principal-pole contribution, at any center. -/
theorem layer4_principal_pole_empty_consumer (s : ℂ) (Y : ℝ) :
    Detector.Smooth.detectorPrincipalPole 0 s Y = 0 := by
  simp [Detector.Smooth.detectorPrincipalPole,Detector.finiteSeries]

/-- The actual principal-pole coefficient generally is nonzero. -/
theorem layer4_principal_pole_nonzero_consumer (t : ℝ) :
    Detector.Smooth.detectorPrincipalPole 1 ((3/4 : ℂ)+(t : ℂ)*Complex.I) 1 ≠ 0 := by
  norm_num [Detector.Smooth.detectorPrincipalPole,Detector.finiteSeries,
    Detector.Smooth.detectorKernel,Complex.ext_iff]

/-- The small-pole estimate includes the exact height and cutoff endpoints. -/
theorem layer4_principal_pole_height64_consumer :
    ‖Detector.Smooth.detectorPrincipalPole 256 ((1/2 : ℂ)+(64 : ℂ)*Complex.I) 4096‖ ≤ 1/16 := by
  apply Detector.Smooth.detectorPrincipalPole_small 256 _ (T := 64)
  all_goals norm_num

/-- The shifted mean keeps the principal residue with a positive sign. -/
theorem layer4_compensated_mean_consumer (X : ℕ) (t : ℝ)
    (hz : riemannZeta ((3/4 : ℂ)+(t : ℂ)*Complex.I) = 0) :
    Detector.Smooth.detectorMean X ((3/4 : ℂ)+(t : ℂ)*Complex.I) 4 =
      Detector.Smooth.detectorPrincipalPole X ((3/4 : ℂ)+(t : ℂ)*Complex.I) 4+
        Detector.Smooth.detectorCriticalIntegral X ((3/4 : ℂ)+(t : ℂ)*Complex.I) 4 := by
  apply Detector.Smooth.detectorMean_at_zero X _ hz
  all_goals norm_num [Complex.ext_iff]

/-- Both ordinate signs are included in the genuine high-zero alternative. -/
theorem layer4_compact_high_zero_consumer (t : ℝ) (ht : 64 ≤ |t|)
    (hz : riemannZeta ((3/4 : ℂ)+(t : ℂ)*Complex.I) = 0) :
    (1/16 : ℝ) ≤ ‖Detector.Smooth.detectorTail 64 ((3/4 : ℂ)+(t : ℂ)*Complex.I) 64‖ ∨
      (1/16 : ℝ) ≤ ‖Detector.Smooth.detectorCriticalIntegral 64 ((3/4 : ℂ)+(t : ℂ)*Complex.I) 64‖ := by
  exact Detector.Smooth.detector_high_zero_dichotomy 64 (by norm_num)
    (by norm_num [Complex.ext_iff]) hz (by norm_num) (by norm_num)
    (T := 64) (by norm_num) (by simpa using ht) (by norm_num) (by norm_num) (by norm_num)

/-- The cubic critical mass is genuinely integrable, including at ordinate zero. -/
theorem layer4_critical_mass_integrable_consumer :
    Integrable (fun u : ℝ => Detector.Smooth.criticalWeight u*
      ‖Detector.Smooth.criticalProduct 1 0 u‖) :=
  Detector.Smooth.criticalProduct_weighted_integrable 1 0

/-- The whole-line weight retains unit mass at ordinate zero, for every scale. -/
theorem layer4_height_weight_origin_consumer (T : ℝ) : Moment.momentHeightWeight T 0 = 1 := by
  simp [Moment.momentHeightWeight,Detector.Smooth.criticalWeight]

/-- Zero height is excluded from the shell-cover theorem for a reason. -/
theorem layer4_height_shell_zero_scale_consumer :
    (⋃ j : ℕ, Moment.momentHeightShell 0 j) = ({0} : Set ℝ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    have hB := Moment.momentHeightShell_subset 0 j hj
    simpa [Moment.momentHeightBall] using hB
  · intro hx
    apply Set.mem_iUnion.mpr
    refine ⟨0,?_⟩
    simpa [Moment.momentHeightShell,Moment.momentHeightBall] using hx

/-- Adjacent ordinates achieve the permitted unit separation. -/
theorem layer4_cubic_kernel_adjacent_consumer (v : ℝ) :
    (∑ x ∈ ({0,1} : Finset ℝ), Detector.Smooth.criticalWeight (v-x)) ≤ 1+4*Real.pi^2/3 := by
  apply Moment.criticalWeight_separated_sum
  intro x hx y hy hxy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at *

/-- The exact lower height bound is covered by the weighted fourth moment. -/
theorem layer4_weighted_fourth_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧ Integrable (fun t : ℝ => Moment.momentHeightWeight 2 t*
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ∧
      (∫ t : ℝ, Moment.momentHeightWeight 2 t*
        ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ≤ C*2*(Real.log 2)^6 := by
  obtain ⟨C,hC,h⟩ := Moment.weighted_zeta_fourth_moment
  exact ⟨C,hC,h 2 (by norm_num)⟩

/-- Cutoff one is included in the weighted Mobius second moment. -/
theorem layer4_weighted_mollifier_one_consumer :
    ∃ C : ℝ, 0 < C ∧
      (∫ t : ℝ, Moment.momentHeightWeight 2 t*
        ‖Detector.finiteSeries (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 1
          ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2) ≤ 3*C := by
  obtain ⟨C,hC,h⟩ := Moment.weighted_mollifier_mean
  refine ⟨C,hC,?_⟩
  have hh := (h 1 le_rfl 2 (by norm_num)).2
  norm_num at hh
  nlinarith

/-- The packed critical mass is bounded even for a single point at height zero. -/
theorem layer4_packed_mass_singleton_consumer :
    ∃ C : ℝ, 0 < C ∧ Detector.Smooth.criticalMass 1 0^4 ≤ C*18*(Real.log 2)^6 := by
  obtain ⟨C,hC,h⟩ := Moment.packed_critical_mass_fourth
  refine ⟨C,hC,?_⟩
  have hh := h 1 le_rfl 2 (by norm_num) ({0} : Finset ℝ) id
    (by intro i hi; simp only [Finset.mem_singleton] at hi; subst i; norm_num)
    (by intro i hi j hj hij; simp_all)
  norm_num at hh
  nlinarith

/-- The dyadic cover includes its top boundary and excludes the retained low range. -/
theorem layer4_shell_boundary_consumer :
    ∃ j ∈ Finset.range 1, 64*(2 : ℝ)^j < 128 ∧ 128 ≤ 128*(2 : ℝ)^j := by
  exact Moment.height_shell_mem 1 128 (by norm_num) (by norm_num)

/-- The balance at sigma=3/4 has the claimed height and density powers. -/
theorem layer4_ingham_balance_consumer :
    Moment.detectorBalanceExponent (3/4) = 6/5 ∧
      Moment.balancedDensityExponent (3/4) = 3/5 := by
  norm_num [Moment.detectorBalanceExponent,Moment.balancedDensityExponent]

/-- Actual counts at sigma=3/4 have exponent 3/5+1/100, without a density hypothesis. -/
theorem layer4_ingham_three_quarters_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (3/4) T : ℝ) ≤ C*T^(61/100 : ℝ) := by
  obtain ⟨C,hC,h⟩ := Zeta.ingham_density_epsilon (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  convert! h (3/4) (by norm_num) T hT using 1 <;> norm_num

/-- The included critical-line endpoint has exponent one plus epsilon. -/
theorem layer4_ingham_critical_line_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (1/2) T : ℝ) ≤ C*T^(101/100 : ℝ) := by
  obtain ⟨C,hC,h⟩ := Zeta.ingham_density_epsilon (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  convert! h (1/2) (by norm_num) T hT using 1 <;> norm_num

/-- The lower height endpoint retains the SAME constant for every sigma. -/
theorem layer4_ingham_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (1/2 : ℝ) 1,
      (Zeta.zeroDensityCount σ 2 : ℝ) ≤ C*2^(3*(1-σ)/(2-σ)+(1/100 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := Zeta.ingham_density_epsilon (1/100) (by norm_num)
  exact ⟨C,hC,fun σ hσ => h σ hσ 2 (by norm_num)⟩

/-- The proved curved theorem supplies a closed linear density input as well. -/
theorem layer4_density_three_consumer : Zeta.HasZeroDensityEstimate 3 :=
  Zeta.hasZeroDensityEstimate_three

/-- Alternating phases have a bound independent of the number of samples. -/
theorem layer4_first_derivative_phase_consumer (N : ℕ) :
    ‖∑ n ∈ Finset.range (N+1), Oscillation.Tools.ExponentialSum.phase ((n : ℝ)/2)‖ ≤ 4 := by
  have hh := Oscillation.Tools.ExponentialSum.first_derivative_sum_bound_succ
    (fun n : ℕ => (n : ℝ)/2) N (1/2) (by norm_num)
    (by intro i hi; push_cast; linarith)
    (by intro i hi; push_cast; linarith)
    (by intro i hi j hj hij; dsimp only; push_cast; linarith)
  convert! hh using 1 <;> norm_num

/-- Negative ordinates use the same actual first-derivative bound. -/
theorem layer4_log_negative_height_consumer :
    ‖∑ n ∈ (Finset.Ioc 4 8 : Finset ℕ), (n : ℂ)^(-(-3 : ℂ)*Complex.I)‖ ≤ 16*Real.pi := by
  have hh := Oscillation.logarithmic_block_first_abs 4 8 (by norm_num) (by norm_num)
    (-3) (by norm_num) (by norm_num)
  convert! hh using 1 <;> norm_num <;> ring

/-- The dyadic boundary V=U is genuinely the empty block. -/
theorem layer4_log_empty_block_consumer (t : ℝ) :
    Oscillation.blockDirichletPolynomial 4 4 (fun _ => 1) t = 0 := by
  simp [Oscillation.blockDirichletPolynomial]

/-- Both signs attain the complete harmonic row at the smallest height. -/
theorem layer4_reciprocal_height_one_consumer :
    (∑ x ∈ ({-1,1} : Finset ℝ), 1/|x|) ≤ 2 := by
  have hh := Oscillation.separated_reciprocals ({-1,1} : Finset ℝ) 1 le_rfl
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> norm_num)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> norm_num)
    (by intro x hx y hy hxy; simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at *)
  simpa only [Real.log_one,add_zero,mul_one] using hh

/-- The analytic energy bound applies at exactly unit-separated touching ordinates. -/
theorem layer4_halasz_two_samples_consumer (a : ℕ → ℂ) :
    (∑ i : Fin 2, ‖Oscillation.blockDirichletPolynomial 1 2 a ((i.val : ℝ)-1/2)‖^2) ≤
      Oscillation.halaszBlockCoefficient 1 1 2*coefficientEnergy (Finset.Ioc 1 2) a := by
  have hh := Oscillation.halasz_block_energy (fun i : Fin 2 => (i.val : ℝ)-1/2)
    1 2 (by norm_num) (by norm_num) (by norm_num) a 1 le_rfl
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num at *)
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using hh

/-- Mixed real parts, including the endpoint one, use the ACTUAL analytic kernel. -/
theorem layer4_halasz_mixed_real_parts_consumer (a : ℕ → ℂ) :
    (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      ‖∑ n ∈ Finset.Ioc 1 2, a n*(n : ℂ)^(-((((1/2 : ℝ)+(i.val : ℝ)/2 : ℝ) : ℂ)+
        ((i.val : ℝ) : ℂ)*Complex.I))‖^2) ≤
      (2+(Real.log 2)^2)*Oscillation.halaszBlockCoefficient 1 1 2*
        coefficientEnergy (Finset.Ioc 1 2) (verticalCoefficients a (1/2)) := by
  have hh := Oscillation.halasz_block_complex_energy (Finset.univ : Finset (Fin 2))
    (fun i => (i.val : ℝ)) (fun i => (1/2 : ℝ)+(i.val : ℝ)/2)
    1 (by norm_num) a 1 (1/2) 1 le_rfl (by norm_num) (by norm_num)
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi j hj hij; fin_cases i <;> fin_cases j <;> norm_num at *)
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,Nat.cast_one,mul_one] using! hh


/-- Zero coefficient energy is included in the unconditional count. -/
theorem layer4_halasz_zero_energy_count_consumer {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ S, |t i| ≤ 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|)
    (hw : ∀ i ∈ S, (1 : ℝ) ≤ ‖∑ n ∈ (Finset.Ioc 1 2 : Finset ℕ),
      (0 : ℂ)*(n : ℂ)^(-((t i : ℂ)*Complex.I))‖) : S = ∅ := by
  have hh := Oscillation.halasz_complex_large_values S t (fun _ => 0)
    1 le_rfl (fun _ => 0) 1 0 0 1 le_rfl zero_lt_one le_rfl (by norm_num)
    (fun _ _ => ⟨le_rfl,le_rfl⟩) ht hs (by simpa using hw)
  simp only [coefficientEnergy,verticalCoefficients,zero_mul,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero,Oscillation.halaszLargeValueBound,mul_zero,zero_div,add_zero] at hh
  exact Finset.card_eq_zero.mp (by exact_mod_cast (le_antisymm hh (Nat.cast_nonneg S.card)))

/-- A common translate can be arbitrarily far outside the original ordinate window. -/
theorem layer4_halasz_shifted_mollifier_head_consumer (c : ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      ‖Detector.finiteSeries (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 1
        ((1/2 : ℂ)+(((i.val : ℝ)+c : ℝ) : ℂ)*Complex.I)‖^2) ≤
      Moment.halaszMollifierMomentBound 1 0 1 2 := by
  have hh := Moment.mollifier_sampled_halasz (Finset.univ : Finset (Fin 2))
    (fun i => (i.val : ℝ)) 1 0 le_rfl (by norm_num) 1 c le_rfl
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi j hj hij; fin_cases i <;> fin_cases j <;> norm_num at *)
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using! hh

/-- The packed analytic bound retains the lower allowed height T=2 and cutoff X=1. -/
theorem layer4_halasz_packed_height_two_consumer :
    (∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ v : ℝ,
      Detector.Smooth.criticalWeight (v-(i.val : ℝ))*
      ‖Detector.finiteSeries (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 1
        ((1/2 : ℂ)+(v : ℂ)*Complex.I)‖^2) ≤
      (∫ u : ℝ, Detector.Smooth.criticalWeight u)*Moment.halaszMollifierMomentBound 1 0 2 2 := by
  have hh := (Moment.packed_mollifier_halasz (Finset.univ : Finset (Fin 2))
    (fun i => (i.val : ℝ)) 1 0 le_rfl (by norm_num) 2 le_rfl
    (by intro i hi; fin_cases i <;> norm_num)
    (by intro i hi j hj hij; fin_cases i <;> fin_cases j <;> norm_num at *)).2
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using! hh

/-- No dyadic levels are required when amplitudes include the splitting endpoint. -/
theorem layer4_dyadic_amplitude_endpoint_consumer (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2) : (∑ i, (x i)^2) ≤ 8 := by
  have hh := Moment.finite_dyadic_second_moment (Finset.univ : Finset (Fin 2)) x
    0 2 0 0 (by norm_num) le_rfl le_rfl
    (by intro i hi; simpa only [pow_zero,mul_one] using hx i)
    (by intro j hj; simp at hj)
  convert! hh using 1 <;> norm_num

/-- The optimized cutoff includes equality B=R, rather than demanding a strict gap. -/
theorem layer4_balanced_moment_cutoff_consumer :
    ∃ V : ℝ, 2 ≤ V ∧ V^2+8/V^4 ≤ 5 := by
  simpa using! Moment.exists_balanced_moment_cutoff 1 1 zero_lt_one le_rfl

/-- Empty sample families need no positivity assumption on the coefficient energy. -/
theorem layer4_halasz_empty_polynomial_count_consumer :
    ((∅ : Finset ℕ).card : ℝ) ≤ Oscillation.criticalPolynomialCountCost 1 1*
      (1/(2 : ℝ)^2+1/(2 : ℝ)^6) := by
  exact Oscillation.critical_polynomial_shifted_count (∅ : Finset ℕ) (fun _ => 0)
    1 le_rfl (fun _ => 0) (by intro n; norm_num) 1 100 2 le_rfl le_rfl
    (by simp) (by simp) (by simp)


/-- The new global estimate improves the previous Ingham exponent at sigma=9/10. -/
theorem layer4_huxley_nine_tenths_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (9/10) T : ℝ) ≤ C*T^(1/4 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Zeta.hasZeroDensityEstimate_twelve_fifths (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  convert! hb (9/10) (by norm_num) T hT using 1 <;> norm_num

/-- The switching endpoint sigma=3/4 is included in the closed global theorem. -/
theorem layer4_huxley_three_quarters_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (3/4) T : ℝ) ≤ C*T^(61/100 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Zeta.hasZeroDensityEstimate_twelve_fifths (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  convert! hb (3/4) (by norm_num) T hT using 1 <;> norm_num

/-- Height two retains one constant for the entire closed sigma interval. -/
theorem layer4_huxley_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (1/2 : ℝ) 1,
      (Zeta.zeroDensityCount σ 2 : ℝ) ≤ C*2^((12/5 : ℝ)*(1-σ)+1/100) := by
  obtain ⟨C,hC,hb⟩ := Zeta.hasZeroDensityEstimate_twelve_fifths (1/100) (by norm_num)
  exact ⟨C,hC,fun σ hσ => hb σ hσ 2 (by norm_num)⟩

/-- The real-part endpoint one is included without discarding the low heights. -/
theorem layer4_huxley_sigma_one_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount 1 T : ℝ) ≤ C*T^(1/100 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Zeta.hasZeroDensityEstimate_twelve_fifths (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  convert! hb 1 (by norm_num) T hT using 1 <;> norm_num

/-- Exact balance powers at the switching endpoint. -/
theorem layer4_huxley_balance_three_quarters_consumer :
    Moment.huxleyMollifierExponent (3/4) = 4/5 ∧
    Moment.huxleyDetectorExponent (3/4) = 6/5 ∧ Moment.huxleyBookExponent (3/4) = 3/5 := by
  norm_num [Moment.huxleyMollifierExponent,Moment.huxleyDetectorExponent,
    Moment.huxleyBookExponent,Moment.huxleyBalanceDenominator]

/-- Exact balance powers at the real-part endpoint one. -/
theorem layer4_huxley_balance_one_consumer :
    Moment.huxleyMollifierExponent 1 = 1/2 ∧
    Moment.huxleyDetectorExponent 1 = 1 ∧ Moment.huxleyBookExponent 1 = 0 := by
  norm_num [Moment.huxleyMollifierExponent,Moment.huxleyDetectorExponent,
    Moment.huxleyBookExponent,Moment.huxleyBalanceDenominator]

/-- Integer rounding preserves the useful square-root mollifier at sigma=1. -/
theorem layer4_huxley_integer_cutoff_consumer (T : ℝ) (hT : 2 ≤ T) :
    ∃ X J : ℕ, 1 ≤ X ∧ T^(1/2 : ℝ) ≤ X ∧ (X : ℝ) ≤ 2*T^(1/2 : ℝ) ∧
      (X : ℝ) ≤ 2*T ∧ X ≤ 2^J ∧
      (J : ℝ) ≤ Moment.halaszUniformCoverConstant*(1+Real.log T) := by
  have hh := Moment.huxley_integer_cutoffs T 1 hT (by norm_num) le_rfl
  simpa only [show Moment.huxleyMollifierExponent 1 = 1/2 by
    norm_num [Moment.huxleyMollifierExponent,Moment.huxleyBalanceDenominator]] using! hh

/-- The lowest high-shell height satisfies the literal principal-pole scale constraints. -/
theorem layer4_huxley_principal_pole_consumer :
    4 ≤ (128 : ℝ)^(6/5 : ℝ) ∧ (128 : ℝ)^(6/5 : ℝ) ≤ 4096 ∧
      1+Real.log (2*(128 : ℝ)^(6/5 : ℝ)+1) ≤ 8*(1+Real.log 128) := by
  have hh := Moment.huxley_detector_scale 128 (3/4) le_rfl (by norm_num) (by norm_num)
  convert! hh using 1 <;> norm_num [Moment.huxleyDetectorExponent,Moment.huxleyBalanceDenominator]

/-- Taking individual powers does not introduce a spurious nonzero mass at X=0. -/
theorem layer4_individual_fourth_zero_cutoff_consumer :
    ∀ T : ℝ, 2 ≤ T → ∀ {ι : Type*} (S : Finset ι) (t : ι → ℝ),
      (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
      (∑ i ∈ S, (Detector.Smooth.criticalMass 0 (t i))^4) ≤ 0 := by
  obtain ⟨C,_,hb⟩ := Moment.sum_critical_mass_fourth
  intro T hT ι S t ht hs
  simpa using hb 0 T hT S t ht hs

/-- All actual-zero and pole constraints are valid for an empty family at T=128. -/
theorem layer4_typeII_empty_consumer :
    ∃ C : ℝ, 0 < C ∧ ((∅ : Finset ℕ).card : ℝ) ≤ C*(128 : ℝ)^(1/10 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.actual_typeII_given_cutoff_count (1/10) (by norm_num)
  refine ⟨C,hC,?_⟩
  have hh := hb 0 128 1 (by norm_num) le_rfl (by norm_num) 1 le_rfl
    (by norm_num) (by norm_num) (∅ : Finset ℕ) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (by simp) (by simp)
  convert! hh using 1 <;> norm_num

/-- The selected integer cutoff includes equality at delta=0. -/
theorem layer4_small_mollifier_zero_exponent_consumer (T : ℝ) (hT : 2 ≤ T) :
    ∃ X : ℕ, 1 ≤ X ∧ (1 : ℝ) ≤ X ∧ (X : ℝ) ≤ 2 ∧ (X : ℝ) ≤ 2*T := by
  simpa using! Moment.small_integer_mollifier T 0 hT le_rfl (by norm_num)

/-- The first permissible high shell satisfies the square-root detector constraints. -/
theorem layer4_sqrt_detector_minimum_height_consumer :
    4 ≤ (128 : ℝ)^(1/2 : ℝ) ∧ (128 : ℝ)^(1/2 : ℝ) ≤ 4096 := by
  convert! Moment.sqrt_detector_scale 128 le_rfl using 1 <;> norm_num

/-- A singleton at n=2 convolves to n=4; this detects pointwise-power coercions. -/
theorem layer4_convolution_power_consumer :
    ((Moment.Powers.blockArithmeticCoefficient (fun _ => (1 : ℂ)) 1 2)^2) 4 = 1 ∧
    ((Moment.Powers.blockArithmeticCoefficient (fun _ => (1 : ℂ)) 1 2)^2) 2 = 0 := by
  have hd4 : Nat.divisorsAntidiagonal 4 = {(1,4),(2,2),(4,1)} := by decide
  have hd2 : Nat.divisorsAntidiagonal 2 = {(1,2),(2,1)} := by decide
  constructor
  · rw [pow_two,ArithmeticFunction.mul_apply,hd4]
    norm_num [Moment.Powers.blockArithmeticCoefficient_apply]
  · rw [pow_two,ArithmeticFunction.mul_apply,hd2]
    norm_num [Moment.Powers.blockArithmeticCoefficient_apply]

/-- Power zero is the convolution unit even when the original block is empty. -/
theorem layer4_empty_block_power_zero_consumer (s : ℂ) :
    Detector.finiteSeries ((Moment.Powers.blockArithmeticCoefficient (fun _ => (1 : ℂ)) 2 1)^0)
      1 s = 1 := by
  simpa using! (Moment.Powers.block_polynomial_power (fun _ => (1 : ℂ)) 2 1 0 s).symm

/-- The lower endpoint is excluded from every positive convolution power. -/
theorem layer4_power_support_boundary_consumer (a : ℕ → ℂ) :
    ((Moment.Powers.blockArithmeticCoefficient a 2 4)^3) 8 = 0 := by
  exact Moment.Powers.positive_power_vanish_below _ 2
    (Moment.Powers.blockArithmeticCoefficient_below a 2 4) 2 8 (by norm_num)

/-- The subpower constant is uniform in the coefficients and includes the maximal power. -/
theorem layer4_uniform_power_coefficients_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ArithmeticFunction ℂ,
      (∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ)) → ∀ n : ℕ, 0 < n →
      ‖(f^4) n‖ ≤ C*(n : ℝ)^(1/100 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.Powers.bounded_powers_coefficients_subpower 1 4 (1/100)
    (by norm_num)
  exact ⟨C,hC,fun f hf n hn => hb f (by simpa using hf) 4 le_rfl n hn⟩

/-- The endpoint sigma=5/6 still permits a power of length exponent exactly one. -/
theorem layer4_huxley_power_window_endpoint_consumer :
    Moment.huxleyPowerUpper (5/6) = 1 ∧
    (2 : ℝ)*(1/2) ≤ Moment.huxleyPowerUpper (5/6) ∧
    Moment.huxleyPowerLower (5/6) ≤ (2 : ℝ)*(1/2) := by
  norm_num [Moment.huxleyPowerUpper,Moment.huxleyPowerLower]

/-- The bounded selection theorem retains a strictly positive lower length. -/
theorem layer4_huxley_short_power_consumer :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Moment.huxleyPowerBudget (1/100) ∧
      Moment.huxleyPowerLower (3/4) ≤ (k : ℝ)*(1/100) ∧
      (k : ℝ)*(1/100) ≤ Moment.huxleyPowerUpper (3/4) := by
  exact Moment.huxley_short_block_power (1/100) (1/100) (3/4)
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)

/-- Both large-value exponents fit the curved exponent at sigma=5/6. -/
theorem layer4_huxley_power_exponents_endpoint_consumer :
    (2/3 : ℝ)*(2-2*(5/6)) ≤ 1/3 ∧ 1+(2/3 : ℝ)*(4-6*(5/6)) ≤ 1/3 := by
  have hh := Moment.huxley_power_window_exponents (5/6) (2/3)
    (by norm_num) (by norm_num) (by norm_num [Moment.huxleyPowerLower,Moment.huxleyPowerUpper])
  convert! hh using 1 <;> norm_num [Moment.huxleyCurvedExponent]

/-- The k=1 decomposition preserves the original, single dyadic block exactly. -/
theorem layer4_power_one_block_consumer (a : ℕ → ℂ) (s : ℂ) :
    (∑ n ∈ Finset.Ioc 1 2, a n*(n : ℂ)^(-s)) =
      ∑ j ∈ Finset.range 1, ∑ n ∈ Finset.Ioc (2^j*1^1) (2*(2^j*1^1)),
        ((Moment.Powers.blockArithmeticCoefficient a 1 2)^1) n*(n : ℂ)^(-s) := by
  simpa only [pow_one] using! Moment.Powers.powered_block_dyadic_decomposition a 1 1
    le_rfl le_rfl s

/-- The curved theorem improves global 12/5 at sigma=4/5. -/
theorem layer4_curved_four_fifths_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (4/5) T : ℝ) ≤ C*T^(307/700 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Zeta.huxley_curved_restricted_density_epsilon (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  convert! hb (4/5) (by norm_num) T hT using 1 <;> norm_num

/-- The endpoint sigma=5/6 is retained in the full, multiplicity-weighted count. -/
theorem layer4_curved_five_sixths_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (5/6) T : ℝ) ≤ C*T^(103/300 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Zeta.huxley_curved_restricted_density_epsilon (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT
  convert! hb (5/6) (by norm_num) T hT using 1 <;> norm_num

/-- One common coefficient includes height two for the entire restricted sigma range. -/
theorem layer4_curved_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (1/2 : ℝ) (5/6),
      (Zeta.zeroDensityCount σ 2 : ℝ) ≤ C*2^(3*(1-σ)/(3*σ-1)+1/100) := by
  obtain ⟨C,hC,hb⟩ := Zeta.huxley_curved_restricted_density_epsilon (1/100) (by norm_num)
  exact ⟨C,hC,fun σ hσ => hb σ hσ 2 (by norm_num)⟩

/-- Empty short-block samples are valid at the exact square-root length. -/
theorem layer4_curved_empty_short_block_consumer :
    ∃ C : ℝ, 0 < C ∧ ((∅ : Finset ℕ).card : ℝ) ≤ C*(4 : ℝ)^(103/300 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.huxley_short_block_epsilon_count 1 (1/2) (1/100)
    (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  have hh := hb 4 (5/6) (by norm_num) (by norm_num) le_rfl 2
    (by norm_num [←Real.sqrt_eq_rpow]) (by norm_num [←Real.sqrt_eq_rpow])
    (fun _ => 0) (by intro n hn; simp) 1 zero_lt_one le_rfl
    (∅ : Finset ℕ) (fun _ => 0) (fun _ => 1) (by simp) (by simp) (by simp) (by simp)
  convert! hh using 1 <;> norm_num [Moment.huxleyCurvedExponent]

/-- Log absorption includes the zero-th logarithmic power. -/
theorem layer4_one_add_log_zero_power_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → 1 ≤ C*T^(1/100 : ℝ) := by
  simpa only [pow_zero] using! Moment.exists_one_add_log_pow_le_rpow 0 (1/100) (by norm_num)

/-- The coefficient-amplitude theorem includes K=0 and the convolution unit. -/
theorem layer4_powered_amplitude_zero_budget_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ → ℂ, ∀ U : ℕ, 1 ≤ U →
      (∀ n ∈ Finset.Ioc U (2*U), ‖a n‖ ≤ (n.divisors.card : ℝ)^0) → ∀ n : ℕ,
      ‖((Moment.Powers.blockArithmeticCoefficient a U (2*U))^0) n‖ ≤ C*(n.divisors.card : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.powered_block_uniform_amplitude 0 0 (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro a U hU ha n
  simpa using hb a U 0 hU le_rfl ha n

/-- The merged detector branches include the first high shell and an empty family. -/
theorem layer4_curved_first_shell_empty_consumer :
    ∃ C : ℝ, 0 < C ∧ ((∅ : Finset ℕ).card : ℝ) ≤ C*(128 : ℝ)^(103/300 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.huxley_curved_separated_high_shell_density (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  have hh := hb 128 (5/6) le_rfl (by norm_num) le_rfl
    (∅ : Finset ℕ) (fun _ => 0) (fun _ => 1) (by simp) (by simp) (by simp)
  convert! hh using 1 <;> norm_num [Moment.huxleyCurvedExponent]

/-- Real block-length selection includes both square-root equalities at T=4. -/
theorem layer4_curved_real_length_selection_consumer :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Moment.huxleyPowerBudget (1/2) ∧
      (4 : ℝ)^Moment.huxleyPowerLower (5/6) ≤ (2 : ℝ)^k ∧
      (2 : ℝ)^k ≤ (4 : ℝ)^Moment.huxleyPowerUpper (5/6) := by
  exact Moment.huxley_short_length_power 4 (1/2) (5/6) 2 (by norm_num) (by norm_num)
    (by norm_num [←Real.sqrt_eq_rpow]) (by norm_num [←Real.sqrt_eq_rpow]) (by norm_num) le_rfl

/-- Zero extension over an empty interval really has zero sum for arbitrary coefficients. -/
theorem layer4_differencing_empty_support_consumer (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) 0, Oscillation.Tools.intervalZeroExtension a 0 n) = 0 := by
  simpa using! Oscillation.Tools.intervalZeroExtension_sum a 0

/-- Shifting by the entire length leaves an empty overlap, including its boundary. -/
theorem layer4_differencing_full_shift_consumer (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) 4, Oscillation.Tools.intervalZeroExtension a 4 (n+4)*
      (starRingEnd ℂ) (Oscillation.Tools.intervalZeroExtension a 4 n)) = 0 := by
  simpa using! Oscillation.Tools.intervalZeroExtension_correlation a 4 4 le_rfl

/-- The exact ported inequality permits zero interval length before H<=N is imposed. -/
theorem layer4_vdc_zero_length_consumer :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) 0, (0 : ℂ)‖^2 ≤ (0 : ℝ) := by
  simpa using! Oscillation.Tools.van_der_corput_interval_exact (fun _ => 0) 0 1 le_rfl 0 le_rfl
    (by simp) (by simp) (by simp)

/-- H=1 is valid: the positive-shift hypothesis is empty, with diagonal term retained. -/
theorem layer4_vdc_unit_shift_consumer :
    ‖∑ n ∈ Finset.Icc 1 1, (1 : ℂ)‖^2 ≤ (2 : ℝ) := by
  simpa using! Oscillation.Tools.van_der_corput_nat_interval (fun _ => 1) 1 1 le_rfl le_rfl
    0 le_rfl (by simp) (by intro h hh hhH; omega)

/-- The shifted derivative formula itself includes t=0, with a zero scale. -/
theorem layer4_log_shift_zero_derivative_consumer :
    |Oscillation.logarithmicShiftSecond 0 1 1| = 0 := by
  have hh := Oscillation.logarithmicShiftSecond_bounds 0 1 1 1 zero_lt_one zero_lt_one
    le_rfl le_rfl (by norm_num)
  have hu := hh.2
  norm_num at hu
  simp only [hu,abs_zero]

/-- Empty prefixes survive the optimized differencing scale. -/
theorem layer4_weyl_empty_block_consumer :
    ‖∑ n ∈ Finset.Ioc (1 : ℕ) 1, (n : ℂ)^(-(1 : ℂ)*Complex.I)‖ ≤
      Oscillation.logarithmicWeylConstant := by
  simpa using! Oscillation.logarithmic_block_weyl 1 1 le_rfl le_rfl (by norm_num)
    1 (by norm_num) (by norm_num)

/-- The actual complex sum is bounded at a negative ordinate too. -/
theorem layer4_weyl_negative_height_consumer :
    ‖∑ n ∈ Finset.Ioc (2 : ℕ) 4, (n : ℂ)^(-(-4 : ℂ)*Complex.I)‖ ≤
      Oscillation.logarithmicWeylConstant*Real.sqrt 2*(4 : ℝ)^(1/6 : ℝ) := by
  simpa using! Oscillation.logarithmic_block_weyl 2 4 (by norm_num) (by norm_num) le_rfl
    (-4) (by norm_num) (by norm_num)

/-- The largest permitted square-root scale is included with equality. -/
theorem layer4_weyl_length_boundary_consumer :
    ‖∑ n ∈ Finset.Ioc (4 : ℕ) 8, (n : ℂ)^(-(4 : ℂ)*Complex.I)‖ ≤
      Oscillation.logarithmicWeylConstant*Real.sqrt 4*(4 : ℝ)^(1/6 : ℝ) := by
  simpa using! Oscillation.logarithmic_block_weyl 4 8 (by norm_num) (by norm_num) le_rfl
    4 (by norm_num) (by norm_num)

/-- A zero overlap remains covered by the actual shifted-correlation bound. -/
theorem layer4_weyl_zero_overlap_consumer :
    ‖∑ n ∈ Finset.Icc 1 0,
      Oscillation.Tools.ExponentialSum.phase (Oscillation.logarithmicPhase 1 (((n+1 : ℕ) : ℝ)+1))*
        (starRingEnd ℂ) (Oscillation.Tools.ExponentialSum.phase
          (Oscillation.logarithmicPhase 1 ((n : ℝ)+1)))‖ ≤
      Oscillation.logarithmicShiftConstant*2 := by
  simpa using! Oscillation.logarithmic_shift_correlation_uniform 1 0 1 1 le_rfl (by norm_num)
    le_rfl le_rfl le_rfl 1 one_ne_zero

/-- The real-part weight includes empty subintervals. -/
theorem layer4_weighted_weyl_empty_consumer :
    ‖∑ n ∈ Finset.Ioc (1 : ℕ) 1, (n : ℂ)^(-((1 : ℂ)+(1 : ℂ)*Complex.I))‖ ≤
      Oscillation.logarithmicWeylConstant := by
  simpa using! Oscillation.logarithmic_block_weighted_weyl 1 1 le_rfl le_rfl (by norm_num)
    1 1 (by norm_num) (by norm_num) (by norm_num)

/-- At beta=1/2 the power of the block length disappears. -/
theorem layer4_weighted_weyl_critical_consumer :
    ‖∑ n ∈ Finset.Ioc (2 : ℕ) 4, (n : ℂ)^(-((1/2 : ℂ)+(4 : ℂ)*Complex.I))‖ ≤
      Oscillation.logarithmicWeylConstant*(4 : ℝ)^(1/6 : ℝ) := by
  simpa using! Oscillation.logarithmic_block_weighted_weyl 2 4 (by norm_num) (by norm_num) le_rfl
    (1/2) 4 (by norm_num) (by norm_num) (by norm_num)

/-- The weighted length boundary retains its negative block exponent. -/
theorem layer4_weighted_weyl_three_quarters_consumer :
    ‖∑ n ∈ Finset.Ioc (4 : ℕ) 8, (n : ℂ)^(-((3/4 : ℂ)+(4 : ℂ)*Complex.I))‖ ≤
      Oscillation.logarithmicWeylConstant*(4 : ℝ)^(-1/4 : ℝ)*(4 : ℝ)^(1/6 : ℝ) := by
  convert! Oscillation.logarithmic_block_weighted_weyl 4 8 (by norm_num) (by norm_num) le_rfl
    (3/4) 4 (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num

/-- A long block violating the short-sum length restriction uses the extra terms. -/
theorem layer4_general_weyl_long_block_consumer :
    ‖∑ n ∈ Finset.Ioc (16 : ℕ) 32, (n : ℂ)^(-(1 : ℂ)*Complex.I)‖ ≤
      Oscillation.logarithmicWeylConstant*(Real.sqrt 16+16*(16 : ℝ)^(1/4 : ℝ)+16) := by
  simpa using! Oscillation.logarithmic_block_general_weyl 16 32 (by norm_num) (by norm_num)
    le_rfl 1 (by norm_num)

/-- Abel's inequality preserves a concrete decreasing weight at its first value's cost. -/
theorem layer4_monotone_weights_consumer :
    ‖∑ n ∈ Finset.range 2, (1/((n : ℝ)+1)) • (1 : ℂ)‖ ≤ (2 : ℝ) := by
  have hh := Oscillation.norm_sum_range_smul_antitone (fun n => 1/((n : ℝ)+1))
    (fun _ => (1 : ℂ)) 2 2 (by norm_num) (by intro n; positivity)
    (by
      intro i j hij
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
    (by
      intro m hm
      simpa using! (show (m : ℝ) ≤ 2 by exact_mod_cast hm))
  simpa using! hh

/-- The linear detector scale obeys the principal-pole bounds at the first high shell. -/
theorem layer4_linear_detector_scale_consumer : (4 : ℝ) ≤ 128 ∧ (128 : ℝ) ≤ 4096 := by
  convert! Moment.linear_detector_scale 128 le_rfl using 1 <;> norm_num

/-- The longer detector's actual Type II count retains negative height exponents. -/
theorem layer4_linear_typeII_negative_exponent_consumer :
    ∃ C : ℝ, 0 < C ∧ ((∅ : Finset ℕ).card : ℝ) ≤ C*(128 : ℝ)^(-99/100 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.actual_typeII_linear_cutoff_epsilon (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  have hh := hb 0 128 1 (by norm_num) le_rfl (by norm_num) 1 le_rfl
    (by norm_num) (by norm_num) (∅ : Finset ℕ) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (by simp) (by simp)
  convert! hh using 1 <;> norm_num

/-- The longer detector includes the endpoint sigma=3/4 where 3-4 sigma vanishes. -/
theorem layer4_linear_typeII_three_quarters_consumer :
    ∃ C : ℝ, 0 < C ∧ ((∅ : Finset ℕ).card : ℝ) ≤ C*(128 : ℝ)^(1/100 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.actual_typeII_linear_cutoff_epsilon (1/100) (by norm_num)
  refine ⟨C,hC,?_⟩
  have hh := hb 0 128 (3/4) (by norm_num) le_rfl le_rfl 1 le_rfl
    (by norm_num) (by norm_num) (∅ : Finset ℕ) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (by simp) (by simp)
  convert! hh using 1 <;> norm_num

/-- A zero mollifier makes the claimed critical-integral sample family have zero count. -/
theorem layer4_linear_typeII_zero_cutoff_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 3/4 ≤ σ →
      ∀ {ι : Type*} (S : Finset ι) (β t : ι → ℝ),
      (∀ i ∈ S, |t i| ≤ T) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
      (∀ i ∈ S, σ ≤ β i ∧ β i ≤ 1) →
      (∀ i ∈ S, (1/16 : ℝ) ≤
        ‖Detector.Smooth.detectorCriticalIntegral 0 ((β i : ℂ)+(t i : ℂ)*Complex.I) T‖) →
      (S.card : ℝ) ≤ 0 := by
  obtain ⟨C,hC,hb⟩ := Moment.integral_alternative_linear_height_count
  refine ⟨C,hC,?_⟩
  intro T hT σ hσ ι S β t ht hs hβ hw
  simpa using! hb 0 T σ hT hσ S β t ht hs hβ hw

/-- A divided block may include the extra endpoint 2 floor(U/d)+1. -/
theorem layer4_divisor_extra_endpoint_consumer :
    (∑ n ∈ (Finset.Ioc 5 10).filter (fun n => 3 ∣ n), n) = 15 := by
  have hh := Detector.Smooth.sum_Ioc_divisible (M := ℕ) 3 5 10 (by norm_num) (fun n => n)
  have he : Finset.Ioc (5/3 : ℕ) (10/3) = {2,3} := by decide
  rw [he] at hh
  norm_num at hh
  exact hh

/-- The empty Mobius cutoff has exactly zero block sum, for arbitrary test values. -/
theorem layer4_mobius_zero_cutoff_expansion_consumer (U V : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc U V, Detector.Smooth.detectorCoefficient 0 n*f n) = 0 := by
  simpa using! Detector.Smooth.detectorCoefficient_block_expansion 0 U V f

/-- The rounding weight bound includes a nonzero remainder at beta=1. -/
theorem layer4_divided_weight_remainder_consumer :
    (3 : ℝ)^(-1 : ℝ)*((5/3 : ℕ) : ℝ)^(-1 : ℝ) ≤ 2*(5 : ℝ)^(-1 : ℝ) := by
  exact Detector.Smooth.divided_real_part_weight 3 5 (by norm_num) (by norm_num) 1
    (by norm_num) le_rfl

/-- Actual smoothing preserves cancellation in a concrete two-term sequence. -/
theorem layer4_smoothed_cancelling_pair_consumer :
    ‖∑ n ∈ Finset.Ioc (1 : ℕ) 3, Detector.Smooth.detectorWeight ((n : ℝ)/4)*
      (if n = 2 then (1 : ℂ) else -1)‖ ≤ 1 := by
  apply Detector.Smooth.norm_smoothed_block_of_prefix 1 3 (by norm_num) 4 1 (by norm_num)
    zero_le_one (fun n => if n = 2 then 1 else -1)
  intro W hW hW3
  interval_cases W <;> norm_num [Finset.sum_Ioc_succ_top]

/-- The pointwise theorem is about the actual, nonempty smoothed detector block. -/
theorem layer4_actual_mobius_weyl_consumer :
    ‖∑ n ∈ Finset.Ioc (1 : ℕ) 2, Detector.Smooth.polynomialCoefficient 1 4 n*
      (n : ℂ)^(-((1/2 : ℂ)+(1 : ℂ)*Complex.I))‖ ≤ 2*(Oscillation.generalWeylCost 1 1+1) := by
  simpa using! Detector.Smooth.polynomial_block_general_weyl 1 1 2 le_rfl le_rfl
    (by norm_num) le_rfl (1/2) 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The second-derivative detector bound includes negative ordinates. -/
theorem layer4_actual_mobius_second_negative_consumer :
    ‖∑ n ∈ Finset.Ioc (1 : ℕ) 2, Detector.Smooth.polynomialCoefficient 1 4 n*
      (n : ℂ)^(-((3/4 : ℂ)+(-1 : ℂ)*Complex.I))‖ ≤ 2*(Oscillation.secondDerivativeCost 1 (-1)+1) := by
  simpa using! Detector.Smooth.polynomial_block_second_derivative 1 1 2 le_rfl le_rfl
    (by norm_num) le_rfl (3/4) (-1) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At sigma=1 the shorter power window still includes its upper endpoint. -/
theorem layer4_upper_short_power_one_consumer :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Moment.huxleyPowerBudget (1/8) ∧
      Moment.huxleyPowerLower 1 ≤ (k : ℝ)*(3/8) ∧
      (k : ℝ)*(3/8) ≤ Moment.huxleyPowerUpper 1 := by
  exact Moment.huxley_general_short_power (1/8) (3/8) 1 (by norm_num) (by norm_num)
    (by norm_num [Moment.huxleyShortCutoff,Moment.huxleyPowerUpper]) (by norm_num) le_rfl

/-- The varying cutoff includes both exact real-part endpoints. -/
theorem layer4_upper_cutoff_endpoints_consumer :
    Moment.huxleyShortCutoff (3/4) = 3/5 ∧ Moment.huxleyShortCutoff 1 = 3/8 := by
  norm_num [Moment.huxleyShortCutoff,Moment.huxleyPowerUpper]

/-- Every long-block exponent has a strict saving above 5/6. -/
theorem layer4_upper_margin_nine_tenths_consumer :
    1/6+(1/2-(9/10 : ℝ))*Moment.huxleyShortCutoff (9/10) ≤ -(1/100 : ℝ)/8 ∧
      -1/4+(5/4-(9/10 : ℝ))*(3/5) ≤ -(1/100 : ℝ)/8 ∧
      -1/3+(1-(9/10 : ℝ))*(3/5) ≤ -(1/100 : ℝ)/8 ∧
      -(9/10 : ℝ)*Moment.huxleyShortCutoff (9/10) ≤ -(1/100 : ℝ)/8 ∧
      1/2-(9/10 : ℝ) ≤ -(1/100 : ℝ)/8 := by
  exact Moment.huxley_upper_exponent_margins (1/100) (9/10) (by norm_num) (by norm_num) (by norm_num)

/-- At the right real-part endpoint the actual Type I estimate still has arbitrary epsilon. -/
theorem layer4_upper_typeI_one_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 128 ≤ T → ∀ X : ℕ,
      T^(1/256 : ℝ) ≤ (X : ℝ) → (X : ℝ) ≤ 2*T^(1/256 : ℝ) →
      ∀ {ι : Type*} (S : Finset ι) (t : ι → ℝ),
      (∀ i ∈ S, T/2 ≤ |t i| ∧ |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
      (∀ i ∈ S, (1/16 : ℝ) ≤
        ‖Detector.Smooth.detectorTail X ((1 : ℂ)+(t i : ℂ)*Complex.I) T‖) →
      (S.card : ℝ) ≤ C*T^(1/100 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Moment.huxley_upper_actual_tail_epsilon_count (1/12) (1/256) (1/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T hT X hXlo hXhi ι S t ht hs hw
  have hh := hb T 1 hT (by norm_num) le_rfl X hXlo hXhi S t (fun _ => 1) ht
    (fun _ _ => ⟨le_rfl,le_rfl⟩) hs hw
  simpa only [Moment.huxleyCurvedExponent,sub_self,mul_zero,zero_div,zero_add] using! hh

/-- At a negative shell endpoint the second-derivative decay retains the same constant. -/
theorem layer4_upper_negative_shell_consumer (T : ℝ) (U : ℕ) (hT : 2 ≤ T)
    (hU : 1 ≤ U) (hlo : T^(3/5 : ℝ) ≤ (U : ℝ)) (hhi : (U : ℝ) ≤ T) :
    (U : ℝ)^(-(9/10 : ℝ))*(Oscillation.secondDerivativeCost U (-T)+1) ≤
      (3*Oscillation.logarithmicSecondConstant+1)*T^(-(1/800 : ℝ)) := by
  have ht : T/2 ≤ |(-T)| ∧ |(-T)| ≤ T := by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ T)]; constructor <;> linarith
  convert Moment.huxley_long_cost_decay T U (1/100) (9/10) (-T) hT hU
    (by norm_num) (by norm_num) (by norm_num) hlo hhi ht using 1 <;> norm_num

/-- The reciprocal shell loss includes q=1, with equality at its lower height. -/
theorem layer4_shell_reciprocal_endpoint_consumer (T : ℝ) (hT : 0 < T) :
    1/(T/2) ≤ 2*T^(-1 : ℝ) := by
  simpa only [Real.rpow_one] using!
    Moment.shell_reciprocal_power T (T/2) 1 hT le_rfl zero_le_one le_rfl

/-- One coefficient covers both real-part endpoints, the transition and an upper point. -/
theorem layer4_full_huxley_common_endpoints_consumer (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (1/2) T : ℝ) ≤ C*T^(3+ε) ∧
      (Zeta.zeroDensityCount (5/6) T : ℝ) ≤ C*T^(1/3+ε) ∧
      (Zeta.zeroDensityCount (9/10) T : ℝ) ≤ C*T^(3/17+ε) ∧
      (Zeta.zeroDensityCount 1 T : ℝ) ≤ C*T^ε := by
  obtain ⟨C,hC,hb⟩ := Zeta.huxley_curved_density_epsilon ε hε
  refine ⟨C,hC,?_⟩
  intro T hT
  refine ⟨?_,?_,?_,?_⟩
  · convert hb (1/2) (by constructor <;> norm_num) T hT using 1 <;> norm_num
  · convert hb (5/6) (by constructor <;> norm_num) T hT using 1 <;> norm_num
  · convert hb (9/10) (by constructor <;> norm_num) T hT using 1 <;> norm_num
  · convert hb 1 (by constructor <;> norm_num) T hT using 1 <;> norm_num

/-- The transition-band constant is chosen before its real part and height. -/
theorem layer4_full_huxley_transition_band_consumer (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 5/6 ≤ σ → σ ≤ min 1 (5/6+ε/16) →
      ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(3*σ-1)+ε) := by
  obtain ⟨C,hC,hb⟩ := Zeta.huxley_curved_density_epsilon ε hε
  refine ⟨C,hC,?_⟩
  intro σ hσlo hσhi T hT
  exact hb σ ⟨by linarith,hσhi.trans (min_le_left _ _)⟩ T hT

/-- All real-part cutoffs include the smallest permitted height with one coefficient. -/
theorem layer4_full_huxley_height_two_consumer (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ ∈ Set.Icc (1/2) 1 →
      (Zeta.zeroDensityCount σ 2 : ℝ) ≤ C*(2 : ℝ)^(3*(1-σ)/(3*σ-1)+ε) := by
  obtain ⟨C,hC,hb⟩ := Zeta.huxley_curved_density_epsilon ε hε
  exact ⟨C,hC,fun σ hσ => hb σ hσ 2 le_rfl⟩

/-- The two sharp joining real parts share one coefficient, including their endpoints. -/
theorem layer4_guth_outer_common_endpoints_consumer (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Zeta.zeroDensityCount (7/10) T : ℝ) ≤ C*T^(9/13+ε) ∧
      (Zeta.zeroDensityCount (4/5) T : ℝ) ≤ C*T^(3/7+ε) := by
  obtain ⟨C,hC,hb⟩ := Zeta.guth_maynard_outer_density_epsilon ε hε
  refine ⟨C,hC,?_⟩
  intro T hT
  constructor
  · convert hb (7/10) (by constructor <;> norm_num) (Or.inl le_rfl) T hT using 1 <;> norm_num
  · convert hb (4/5) (by constructor <;> norm_num) (Or.inr le_rfl) T hT using 1 <;> norm_num

/-- At sigma=3/4 the desired exponent is strictly smaller than both proved classical curves. -/
theorem layer4_guth_middle_strict_gap_consumer :
    15*(1-(3/4 : ℝ))/(3+5*(3/4)) <
      min (3*(1-(3/4 : ℝ))/(2-3/4)) (3*(1-(3/4 : ℝ))/(3*(3/4)-1)) := by
  norm_num

/-- A matrix entry on the plateau is one: the sampling model is nonempty and nonzero. -/
theorem layer4_gm_nonzero_matrix_consumer (cutoff : GuthMaynard.GMSmoothCutoff) :
    GuthMaynard.gmMatrix cutoff 5 {0} ⟨0,by simp⟩
      ⟨6,by norm_num [GuthMaynard.dyadicInterval]⟩ = 1 := by
  change (cutoff ((6 : ℝ)/5) : ℂ)*(6 : ℂ)^((0 : ℂ)*Complex.I) = 1
  rw [cutoff.equals_one (6/5) (by constructor <;> norm_num)]
  simp

/-- The literal closed source sum retains its left endpoint. -/
theorem layer4_gm_closed_endpoint_consumer :
    GuthMaynard.publishedSourceDirichletPoly 1 (fun _ => 1) 0 = 2 ∧
      GuthMaynard.sourceDirichletPoly 1 (fun _ => 1) 0 = 1 := by
  norm_num [GuthMaynard.publishedSourceDirichletPoly,GuthMaynard.publishedDyadicInterval,
    GuthMaynard.sourceDirichletPoly,GuthMaynard.dyadicInterval]

/-- A flat two-point spectrum has zero dispersion but needs the positive average branch. -/
theorem layer4_gm_flat_spectrum_consumer :
    (1 : ℝ)^6 ≤ max (4*(2-2^3/2^2)) (8*2^3/2^3) := by
  have hh := GuthMaynard.coordinate_sixth_le_trace_dispersion_max
    (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℝ)) 0 (Finset.mem_univ _)
  simpa only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,
    one_pow,mul_one] using! hh

/-- Absolute real arguments preserve the reciprocal-conjugation identity on the negative axis. -/
theorem layer4_gm_negative_reciprocal_consumer (W : Finset ℝ) :
    GuthMaynard.gmR W (-2) = star (GuthMaynard.gmR W (-1/2)) := by
  convert GuthMaynard.gmR_reciprocal W (-1/2) (by norm_num) using 1 <;> norm_num

/-- The first-trace main term is the literal real mass, with O(N^-100) error. -/
theorem layer4_gm_poisson_first_trace_consumer (cutoff : GuthMaynard.GMSmoothCutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (W : Finset ℝ), 0 < N →
      (W.card : ℝ) ≤ (N : ℝ)^3 →
      ‖Matrix.trace (GuthMaynard.gmMatrix cutoff N W*
        (GuthMaynard.gmMatrix cutoff N W).conjTranspose)-
        (N : ℂ)*(W.card : ℂ)*(((∫ x : ℝ, cutoff x^2) : ℝ) : ℂ)‖ ≤ K/(N : ℝ)^100 := by
  simpa only [GuthMaynard.gmCutoffL2Sq] using
    GuthMaynard.gmMatrix_hilbertSchmidt_trace_estimate_hundred cutoff 3

/-- Both support endpoints vanish, even though the polynomial indexing is half-open. -/
theorem layer4_gm_cutoff_endpoints_consumer (cutoff : GuthMaynard.GMSmoothCutoff) :
    cutoff 1 = 0 ∧ cutoff 2 = 0 :=
  ⟨GuthMaynard.gmSmoothCutoff_eq_zero_at_one cutoff,
    GuthMaynard.gmSmoothCutoff_eq_zero_at_two cutoff⟩

/-- One constant controls all ordinates and both signs of the Fourier frequency. -/
theorem layer4_gm_uniform_fourier_consumer (cutoff : GuthMaynard.GMSmoothCutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ξ : ℝ,
      |ξ|^4*‖GuthMaynard.gmTraceFourier cutoff t ξ‖ ≤ C*(1+|t|)^4 :=
  GuthMaynard.gmTraceFourier_uniform_decay cutoff 4

/-- Negative Fourier frequencies reverse the ordinate and conjugate the answer. -/
theorem layer4_gm_fourier_negative_consumer (cutoff : GuthMaynard.GMSmoothCutoff)
    (t : ℝ) : GuthMaynard.gmTraceFourier cutoff t (-2) =
      star (GuthMaynard.gmTraceFourier cutoff (-t) 2) :=
  GuthMaynard.gmTraceFourier_neg_eq_conj cutoff t 2

/-- The zero Fourier coefficient decays in either sign of the Mellin ordinate. -/
theorem layer4_gm_zero_mode_decay_consumer (cutoff : GuthMaynard.GMSmoothCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      |t|^6*‖GuthMaynard.gmTraceFourier cutoff t 0‖ ≤ C :=
  GuthMaynard.gmTraceFourier_zero_uniform_decay_source cutoff 6

/-- The complete nonzero-mode tail is summable with explicit ordinate dependence. -/
theorem layer4_gm_full_tail_consumer (cutoff : GuthMaynard.GMSmoothCutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ t : ℝ,
      ‖GuthMaynard.gmTraceNonzeroTailAt cutoff N t‖ ≤ K*(1+|t|)^4/(N : ℝ)^3 := by
  simpa only [show (4 : ℕ)-1 = 3 from rfl] using
    GuthMaynard.gmTraceNonzeroTailAt_bound cutoff 4 (by norm_num)

/-- A one-separated pair can occupy both endpoints of [0,1]. -/
theorem layer4_gm_packing_endpoints_consumer :
    (({0,1} : Finset ℝ).card : ℝ) ≤ 2 := by
  have hs : GuthMaynard.IsSeparated 1 ({0,1} : Finset ℝ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [Real.dist_eq]
  have hi : GuthMaynard.InBaseInterval 1 ({0,1} : Finset ℝ) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  simpa only [mul_one] using GuthMaynard.gmSeparated_card_le_two_height le_rfl hs hi

/-- Any positive separation exponent gives the one-tail power saving, uniformly in scale. -/
theorem layer4_gm_one_tail_consumer (cutoff : GuthMaynard.GMSmoothCutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (W : Finset ℝ) (T : ℝ),
      0 < N → 1 ≤ (N : ℝ) → 1 ≤ T → (N : ℝ) ≤ T → T ≤ (N : ℝ)^2 →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → T^(1/100 : ℝ) ≤ dist x y) →
      (∀ x ∈ W, x ∈ Set.Icc 0 T) →
      ‖GuthMaynard.gmCubicS1 cutoff N W‖ ≤ K/T^10 := by
  obtain ⟨K,hK,h⟩ := GuthMaynard.gmCubicS1_estimate cutoff (1/100) (by norm_num)
  exact ⟨K,hK,fun N W T hN hN1 hT hNT hTN hs hi => h N W hN hN1 hT hNT hTN hs hi⟩

/-- The all-zero-mode main term is N^3 R times the cube of the actual cutoff mass. -/
theorem layer4_gm_zero_main_consumer (cutoff : GuthMaynard.GMSmoothCutoff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (W : Finset ℝ) (T : ℝ),
      0 < N → 1 ≤ T → (N : ℝ) ≤ T →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → T^ε ≤ dist x y) →
      (∀ x ∈ W, x ∈ Set.Icc 0 T) →
      ‖GuthMaynard.gmCubicZeroMode cutoff N W -
        (N : ℂ)^3*(W.card : ℂ)*((((∫ x : ℝ, cutoff x^2) : ℝ) : ℂ))^3‖ ≤ K/T^100 := by
  obtain ⟨K,hK,h⟩ := GuthMaynard.gmCubicZeroMode_main_term cutoff ε hε
  refine ⟨K,hK,?_⟩
  intro N W T hN hT hNT hs hi
  simpa only [GuthMaynard.gmCubicDiagonalMain,GuthMaynard.gmCutoffL2Sq] using
    h N W hN hT hNT hs hi

/-- The smoothing reserve is capped for large epsilon, as required by scale selection. -/
theorem layer4_gm_reflection_reserve_consumer :
    GuthMaynard.gmReflectionEta 2 = 1/16 := by
  norm_num [GuthMaynard.gmReflectionEta]

/-- Rounding retains a positive reflected length at the smallest algebraic scale. -/
theorem layer4_gm_reflection_ceil_consumer :
    GuthMaynard.gmReflectionLength 1 1 1 0 = 1 := by
  norm_num [GuthMaynard.gmReflectionLength,GuthMaynard.gmReflectionHeight]

/-- The symmetric real-power tail has its exact two-sided normalization. -/
theorem layer4_gm_symmetric_power_tail_consumer :
    (∫ u : ℝ in (Set.Icc (-2 : ℝ) 2)ᶜ, |u|^(-(3 : ℝ))) = 1/4 := by
  have h := GuthMaynard.integral_abs_rpow_compl_Icc
    (a := -3) (H := 2) (by norm_num) (by norm_num)
  norm_num [Real.rpow_neg,Real.rpow_natCast] at h ⊢
  exact h

/-- The actual scaled tail has one reflection constant for both signs of the ordinate. -/
theorem layer4_gm_complete_reflection_consumer (cutoff : GuthMaynard.GMSmoothCutoff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C T_min : ℝ, 0 < C ∧ 1 ≤ T_min ∧ ∀ (T T₀ t : ℝ) (N : ℕ),
      T_min ≤ T → 0 < N → (N : ℝ) ≤ T → T^ε ≤ T₀ →
      T₀ ≤ |t| → |t| ≤ 2*T₀ → |t| ≤ T →
      ‖GuthMaynard.gmTraceNonzeroTailAt cutoff N (-t)‖ ≤
        (N : ℝ)*C/Real.sqrt T₀*
          (∫ u in -(GuthMaynard.gmReflectionHeight T ε)..(GuthMaynard.gmReflectionHeight T ε),
            ‖GuthMaynard.gmReflectionDirichletPoly (-t)
              (GuthMaynard.gmReflectionLength T ε N (-t)) u‖)+C/T^(100 : ℝ) := by
  obtain ⟨C,T_min,hC,hT_min,h⟩ :=
    GuthMaynard.gmScaledQuantitativeSmoothReflection_native cutoff 100 ε (by norm_num) hε
  refine ⟨C,T_min,hC,hT_min,?_⟩
  intro T T₀ t N hT hN hNT hT₀ hlo hhi ht
  exact h hT hN hNT hT₀ (by simpa only [abs_neg] using hlo)
    (by simpa only [abs_neg] using hhi) (by simpa only [abs_neg] using ht)

/-- The empty convolution product has coefficient one at the target one. -/
theorem layer4_hb_zeroth_power_consumer (N : ℕ) (a : ℕ → ℂ) :
    GuthMaynard.finitePowCoeff N 0 a 1 = 1 := by
  simp [GuthMaynard.finitePowCoeff]

/-- The actual source localization keeps its one-sided rounding at N=30. -/
theorem layer4_hb_localization_rounding_consumer :
    GuthMaynard.gmSourceLeftScale 30 = 25 ∧ GuthMaynard.gmSourceRightScale 30 = 34 := by
  norm_num [GuthMaynard.gmSourceLeftScale,GuthMaynard.gmSourceRightScale]

/-- The exact Montgomery constant controls actual single-column samples. -/
theorem layer4_hb_sampling_single_column_consumer (T : ℝ) (W : Finset ℝ) (a : ℕ → ℂ)
    (hT : 1 ≤ T) (hs : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hi : ∀ x ∈ W, x ∈ Set.Icc 0 T) :
    (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc 1 2, a n*(n : ℂ)^(-(t : ℂ)*Complex.I)‖^2) ≤
      (3*(2+2*(5*Real.pi+1)))*(T+1)*∑ n ∈ Finset.Ioc 1 2, ‖a n‖^2 := by
  simpa only [Nat.cast_one,show 2*(1 : ℕ) = 2 from rfl] using
    GuthMaynard.montgomery_mean_value_estimate 1 T W a (by norm_num) hT hs hi

/-- The literal ordered-difference diagonal has exact mass R*N^2. -/
theorem layer4_hb_diagonal_consumer (N : ℕ) (W : Finset ℝ) :
    (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2*N),
      (n : ℂ)^((((t-t : ℝ) : ℂ))*Complex.I)‖^2) = (W.card : ℝ)*(N : ℝ)^2 := by
  simpa only [GuthMaynard.sourceDirichletPoly,GuthMaynard.dyadicInterval,one_mul] using
    GuthMaynard.heathBrownCoefficientOne_diagonal N W

/-- A real two-point difference set has four actual unit-column contributions. -/
theorem layer4_hb_two_point_moment_consumer :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      4 ≤ C*T^(1/100 : ℝ)*(6+(2 : ℝ)^(5/4 : ℝ)*T^(1/2 : ℝ)) := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := GuthMaynard.heathBrownDifferenceSetMeanSquare_native
    (1/100) (by norm_num)
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro T hT
  have hT1 : 1 ≤ T := hT₀.trans hT
  have hs : GuthMaynard.IsSeparated 1 ({0,1} : Finset ℝ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [Real.dist_eq]
  have hi : GuthMaynard.InBaseInterval T ({0,1} : Finset ℝ) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith
  have hn (x : ℝ) : ‖GuthMaynard.sourceDirichletPoly 1 (fun _ => 1) x‖^2 = 1 := by
    have hx : ‖(((2 : ℝ) : ℂ))^((x : ℂ)*Complex.I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp
    norm_num [GuthMaynard.sourceDirichletPoly,GuthMaynard.dyadicInterval]
    left
    convert hx using 1 <;> norm_num
  have hh := h 1 T ({0,1} : Finset ℝ) (fun _ => 1) (by norm_num) hT hs hi
    (by intro n hn; norm_num)
  norm_num [hn] at hh
  exact hh

/-- k=2 retains all three S2 powers, including 13/8 and the fourth root of height. -/
theorem layer4_gm_s2_k_two_consumer (cutoff : GuthMaynard.GMSmoothCutoff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ (N : ℕ) (T : ℝ) (W : Finset ℝ),
      0 < N → T₀ ≤ T → (N : ℝ) ≤ T →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → T^ε ≤ dist x y) →
      (∀ x ∈ W, x ∈ Set.Icc 0 T) →
      ‖GuthMaynard.gmCubicS2 cutoff N W‖ ≤
        C*T^ε*((N : ℝ)^2*(W.card : ℝ)^2+T*(N : ℝ)*(W.card : ℝ)^(3/2 : ℝ)+
          (N : ℝ)^2*(W.card : ℝ)^(13/8 : ℝ)*T^(1/4 : ℝ)) := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := GuthMaynard.gmCubicS2_estimate cutoff (k := 2) (by norm_num) ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W hN hT hNT hs hi
  have hb := h W hN hT hNT hs hi
  norm_num [GuthMaynard.gmS2PaperShape_eq] at hb
  exact hb

/-- The complete Poisson-tail moment has the matching k=2 powers before the outer N. -/
theorem layer4_gm_tail_moment_k_two_consumer (cutoff : GuthMaynard.GMSmoothCutoff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ (N : ℕ) (T : ℝ) (W : Finset ℝ),
      0 < N → T₀ ≤ T → (N : ℝ) ≤ T → W.Nonempty →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → T^ε ≤ dist x y) →
      (∀ x ∈ W, x ∈ Set.Icc 0 T) →
      (∑ t ∈ W, ∑ u ∈ W, ‖GuthMaynard.gmTraceNonzeroTailAt cutoff N (t-u)‖^2) ≤
        C*T^ε*((N : ℝ)*(W.card : ℝ)^2+T*(W.card : ℝ)^(3/2 : ℝ)+
          (N : ℝ)*(W.card : ℝ)^(13/8 : ℝ)*T^(1/4 : ℝ)) := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := GuthMaynard.gmTraceNonzeroDifferenceMoment_estimate
    cutoff (k := 2) (by norm_num) ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W hN hT hNT hW hs hi
  have hb := h W hN hT hNT hW hs hi
  norm_num [GuthMaynard.gmS2TracePaperShape,GuthMaynard.gmTraceNonzeroDifferenceMoment_eq_source] at hb
  exact hb

/-- Empty row sets are included in the full S2 result. -/
theorem layer4_gm_s2_empty_consumer (cutoff : GuthMaynard.GMSmoothCutoff) (N : ℕ) :
    GuthMaynard.gmCubicS2 cutoff N ∅ = 0 := by
  simp [GuthMaynard.gmCubicS2]

/-- A one-point actual S3 bound keeps both the admissible length window and the error. -/
theorem layer4_gm_s3_singleton_consumer (cutoff : GuthMaynard.GMSmoothCutoff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ (N : ℕ) (T : ℝ),
      T₀ ≤ T → 0 < N → (N : ℝ) ≤ T → T^(2/3 : ℝ) ≤ (N : ℝ) →
      ‖GuthMaynard.gmCubicS3 cutoff N {0}‖ ≤ C*T^(2+ε)+C/T^90 := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := GuthMaynard.gmCubicS3_prop8_1_native cutoff ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T hT hN hNT hlo
  have hs : GuthMaynard.IsSeparated 1 ({0} : Finset ℝ) := by simp [GuthMaynard.IsSeparated]
  have hi : GuthMaynard.InBaseInterval T ({0} : Finset ℝ) := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact ⟨le_rfl,by linarith [hT₀]⟩
  have he : GuthMaynard.ApproxAddEnergy 1 ({0} : Finset ℝ) = 1 := by
    unfold GuthMaynard.ApproxAddEnergy GuthMaynard.approximateAdditiveQuadruples
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
    norm_num [Finset.filter_insert,Finset.filter_singleton]
  simpa only [he,Finset.card_singleton,Nat.cast_one,Real.sqrt_one,mul_one] using
    h hT hN hNT hlo hs hi

/-- The paper and source energies differ at the unit boundary: their values are 6 and 14. -/
theorem layer4_gm_energy_boundary_consumer :
    GuthMaynard.strictAddEnergy ({0,1} : Finset ℝ) = 6 ∧
      GuthMaynard.ApproxAddEnergy 1 ({0,1} : Finset ℝ) = 14 := by
  unfold GuthMaynard.strictAddEnergy GuthMaynard.ApproxAddEnergy
    GuthMaynard.approximateAdditiveQuadruples
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  norm_num [Finset.filter_insert,Finset.filter_singleton]

/-- The factor-three bridge is unconditional, even for empty or unseparated finite sets. -/
theorem layer4_gm_energy_comparison_consumer (W : Finset ℝ) :
    GuthMaynard.strictAddEnergy W ≤ GuthMaynard.ApproxAddEnergy 1 W ∧
      GuthMaynard.ApproxAddEnergy 1 W ≤ 3*GuthMaynard.strictAddEnergy W :=
  ⟨GuthMaynard.strict_energy_le_closed W,GuthMaynard.closed_energy_le_three_strict W⟩

open Density.GuthMaynard in
/-- Negative scales require the absolute scale in the tolerance. -/
theorem layer4_gm_affine_negative_scale_consumer (W : Finset ℝ) :
    ApproxAddEnergy 2 (gmScale (-2) W) = ApproxAddEnergy 1 W := by
  simpa using approxAddEnergy_scale 1 (-2) (by norm_num) W

open Density.GuthMaynard in
/-- Translation retains closed boundary contributions. -/
theorem layer4_gm_affine_translated_boundary_consumer :
    ApproxAddEnergy 1 ({17,18} : Finset ℝ) = 14 := by
  unfold ApproxAddEnergy approximateAdditiveQuadruples
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  norm_num [Finset.filter_insert,Finset.filter_singleton]

open Density.GuthMaynard in
/-- The selected-scale functional vanishes for the zero source. -/
theorem layer4_gm_affine_zero_source_consumer (M : ℕ) (hM : 0 < M) :
    gmAffineJ (fun _ : ℝ => 0) M = 0 := by
  apply le_antisymm
  · have h := gmAffineJ_le_crude (f := fun _ : ℝ => 0) (by simp) hM
    simpa using h
  · exact gmAffineJ_nonneg (fun _ : ℝ => 0) hM

open Density.GuthMaynard in
/-- The actual smoother preserves the exact cutoff mass factor. -/
theorem layer4_gm_affine_mass_consumer (T : ℝ) (hT : 0 < T) (f : SchwartzMap ℝ ℝ) :
    (∫ u : ℝ, gmAffineTildeSchwartz T hT f u) =
      (∫ x : ℝ, T*gmCubicLocalBump (T*x))*(∫ x : ℝ, f x) :=
  integral_gmAffineTildeSchwartz_eq_mul T hT f

open Density.GuthMaynard in
/-- Natural gcd division really needs the possible endpoint 2M+1. -/
theorem layer4_gm_gcd_rounding_consumer :
    gmDyadicIntervalPlus 2 = ({3,4,5} : Finset ℕ) ∧
      gmDyadicIntervalPlus 0 = ({1} : Finset ℕ) := by
  constructor <;> ext n <;> simp [gmDyadicIntervalPlus] <;> omega

open Density.GuthMaynard in
/-- A singleton tests both terms of Proposition 10.1 and its negligible remainder. -/
theorem layer4_gm_refined_s3_singleton_consumer (cutoff : GMSmoothCutoff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ 4096 ≤ T₀ ∧ ∀ (N : ℕ) (T : ℝ),
      T₀ ≤ T → 0 < N → (N : ℝ) ≤ T → T^(2/3 : ℝ) ≤ (N : ℝ) →
      ‖gmCubicS3 cutoff N {0}‖ ≤ C*(T^(2+ε)+T^(1+ε)*(N : ℝ))+C/T^90 := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmCubicS3_prop10_1_native cutoff ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T hT hN hNT hlo
  have hs : IsSeparated 1 ({0} : Finset ℝ) := by simp [IsSeparated]
  have hi : InBaseInterval T ({0} : Finset ℝ) := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact ⟨le_rfl,by linarith [hT₀]⟩
  have he : ApproxAddEnergy 1 ({0} : Finset ℝ) = 1 := by
    unfold ApproxAddEnergy approximateAdditiveQuadruples
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
    norm_num [Finset.filter_insert,Finset.filter_singleton]
  simpa only [he,Finset.card_singleton,Nat.cast_one,Real.sqrt_one,mul_one] using
    h hT hN hNT hlo hs hi

open Density.GuthMaynard in
/-- The large-value energy bound is support-local and keeps the 21/8 power. -/
theorem layer4_gm_energy_sigma_three_quarters_consumer (ε : ℝ) (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ 4 ≤ T₀ ∧
      ∀ (N : ℕ) (T : ℝ) (W : Finset ℝ) (b : ℕ → ℂ),
        0 < N → T₀ ≤ T → (N : ℝ) ≤ T → T^(3/4 : ℝ) ≤ (N : ℝ) →
        IsSeparated 1 W → InBaseInterval T W →
        (∀ n ∈ Finset.Ioc N (2*N), ‖b n‖ ≤ 1) →
        (∀ t ∈ W, (N : ℝ)^(3/4 : ℝ) ≤ ‖sourceDirichletPoly N b t‖) →
        (ApproxAddEnergy 1 W : ℝ) ≤ C*T^ε*
          ((W.card : ℝ)*(N : ℝ)+(W.card : ℝ)^(21/8 : ℝ)*T^(1/4 : ℝ)*(N : ℝ)^(-1/2 : ℝ)+
            (W.card : ℝ)^3*(N : ℝ)^(-1/2 : ℝ)) := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmEnergy_prop11_1_native ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W b hN hT hNT hlo hs hi hb hv
  have hh := h N T (3/4) W b hN hT hNT hlo hs hi hb hv
  norm_num at hh ⊢
  exact hh

open Density.GuthMaynard in
/-- Substituting sigma=3/4 checks the 29/16 frequency-cardinality exponent. -/
theorem layer4_gm_energy_s3_sigma_three_quarters_consumer (cutoff : GMSmoothCutoff)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 < C ∧ 4096 ≤ T₀ ∧
      ∀ (N : ℕ) (T : ℝ) (W : Finset ℝ) (b : ℕ → ℂ),
        0 < N → T₀ ≤ T → (N : ℝ) ≤ T → T^(3/4 : ℝ) ≤ (N : ℝ) →
        IsSeparated 1 W → InBaseInterval T W →
        (∀ n ∈ Finset.Ioc N (2*N), ‖b n‖ ≤ 1) →
        (∀ t ∈ W, (N : ℝ)^(3/4 : ℝ) ≤ ‖sourceDirichletPoly N b t‖) →
        ‖gmCubicS3 cutoff N W‖ ≤ C*T^ε*
          (T^2*(W.card : ℝ)^(3/2 : ℝ)+T*(W.card : ℝ)*(N : ℝ)^(3/2 : ℝ)+
            T*(W.card : ℝ)^2*(N : ℝ)^(3/4 : ℝ)+
            T^(9/8 : ℝ)*(W.card : ℝ)^(29/16 : ℝ)*(N : ℝ)^(3/4 : ℝ))+C/T^90 := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmCubicS3_prop11_2_native cutoff ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W b hN hT hNT hlo hs hi hb hv
  have hh := h N T (3/4) W b hN hT hNT hlo hs hi hb hv
  norm_num at hh ⊢
  exact hh

open Density.GuthMaynard in
/-- At N=1 two unit summands attain V=2, with a large off-support coefficient. -/
theorem layer4_gm_closed_left_endpoint_consumer (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∃ T₀ ≥ 1, ∀ T ≥ T₀,
      (1 : ℝ) ≤ C * T^ε * (5/16 + T/16) := by
  obtain ⟨C, T₀, hC, hT₀, h⟩ := guthMaynardLargeValues_published_native ε hε
  refine ⟨C, hC, T₀, hT₀, ?_⟩
  intro T hT
  let b (n : ℕ) : ℂ := if n = 0 then 100 else 1
  have hcoeff (n : ℕ) (hn : n ∈ publishedDyadicInterval 1) : ‖b n‖ ≤ 1 := by
    have hn' := (Finset.mem_Icc.mp hn).1
    simp [b, show n ≠ 0 by omega]
  have hval : (2 : ℝ) ≤ ‖publishedSourceDirichletPoly 1 b 0‖ := by
    have hI : publishedDyadicInterval 1 = ({1,2} : Finset ℕ) := by decide
    simp [publishedSourceDirichletPoly, hI, b]
    rw [show (1 : ℂ) + 1 = 2 by norm_num]
    norm_num
  have hh := h 1 2 T b {0} (by norm_num) hT (by norm_num) hcoeff
    (by simp [IsSeparated])
    (by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      exact ⟨le_rfl, by linarith⟩)
    (by simpa using hval)
  norm_num [Real.rpow_neg_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hh
  convert hh using 1 <;> ring

/-- The central point genuinely uses the Guth–Maynard exponent 5/9. -/
theorem layer4_gm_central_three_quarters_consumer (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ T ≥ (2 : ℝ),
      (Zeta.zeroDensityCount (3/4) T : ℝ) ≤ C*T^(5/9+ε) := by
  obtain ⟨C,hC,h⟩ := Zeta.guth_maynard_central_density_epsilon ε hε
  exact ⟨C,hC,fun T hT => by
    have hh := h (3/4) (by norm_num [Set.mem_Icc]) T hT
    norm_num at hh ⊢
    exact hh⟩

/-- The boundary and the first nontrivial cutoff exercise the divisor energy bridge. -/
theorem layer4_fourth_moment_divisor_energy_consumer :
    (∑ n ∈ Finset.Icc (1 : ℕ) (0^4), (n.divisors.card : ℝ)^2/n) = 0 ∧
      (1 : ℝ)/4 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (1^4), (n.divisors.card : ℝ)^2/n := by
  refine ⟨by simp,?_⟩
  simpa [harmonic] using Moment.divisor_square_harmonic_fourth_lower 1

/-- The cumulative fourth moment dominates every smaller logarithm power
after dividing by the height. -/
theorem layer4_fourth_moment_cubic_scale_consumer :
    Tendsto (fun T : ℝ => (∫ t : ℝ in 0..T,
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/(T*(Real.log T)^3)) atTop atTop := by
  obtain ⟨c,T₀,hc,hT₀,h⟩ := Zeta.zeta_fourth_moment_log_four_lower
  have hcLog : Tendsto (fun T : ℝ => c*Real.log T) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hc Real.tendsto_log_atTop
  apply tendsto_atTop_mono' atTop _ hcLog
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hT₁ : 1 < T := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hT₀.trans hT)
  have hlog : 0 < Real.log T := Real.log_pos hT₁
  apply (le_div_iff₀ (mul_pos (zero_lt_one.trans hT₁) (pow_pos hlog _))).2
  convert h T hT using 1
  ring

/-- A cutoff between one and two includes exactly the first divisor coefficient. -/
theorem layer4_harmonic_divisor_square_fractional_consumer :
    Moment.harmonicDivisorSquare (3/2) = 1 := by
  have h : ⌊(3/2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  norm_num [Moment.harmonicDivisorSquare,h]

/-- The normalized diagonal has the same exact coefficient at integer heights. -/
theorem layer4_harmonic_divisor_square_integer_limit_consumer :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^2/(n : ℝ))/
      (Real.log N)^4) atTop (𝓝 (1/(4*Real.pi^2))) := by
  simpa only [Function.comp_def,Moment.harmonicDivisorSquare,Nat.floor_natCast] using
    Moment.harmonicDivisorSquare_tendsto_log_four.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

/-- At unit ratio both the sum and the predicted main term vanish. -/
theorem layer4_divisor_band_empty_consumer (x : ℝ) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊1*x⌋₊, (n.divisors.card : ℝ)^2/n) -
      Real.log 1/Real.pi^2*Real.log x^3 = 0 := by
  simp

/-- The dyadic band has the explicit leading coefficient at real endpoints. -/
theorem layer4_divisor_band_dyadic_consumer :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊,
      (n.divisors.card : ℝ)^2/n)/Real.log x^3) atTop (𝓝 (Real.log 2/Real.pi^2)) :=
  Moment.harmonicDivisorSquare_band_tendsto (c := fun _ => 2)
    tendsto_const_nhds (Eventually.of_forall fun _ => by norm_num)

/-- A moving ratio tending to one gives vanishing normalized energy. -/
theorem layer4_divisor_band_shrinking_consumer :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊(1+x⁻¹)*x⌋₊,
      (n.divisors.card : ℝ)^2/n)/Real.log x^3) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1+x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hh : ∀ᶠ x : ℝ in atTop, 1 ≤ 1+x⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact le_add_of_nonneg_right (by positivity)
  simpa using Moment.harmonicDivisorSquare_band_tendsto h hh

/-- The unweighted result specializes to integer cutoffs, including one. -/
theorem layer4_divisor_square_integer_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^2) -
        N*(Real.log N)^3/Real.pi^2| ≤ C*N*(1+Real.log N)^2 := by
  obtain ⟨C,hC,h⟩ := Moment.abs_divisorSquare_sum_sub_main
  exact ⟨C,hC,fun N hN => by simpa only [Nat.floor_natCast] using h N (by exact_mod_cast hN)⟩

/-- At the exact length boundary the two-term formula applies on either
side of the origin, including intervals which cross zero. -/
theorem layer4_divisor_mean_boundary_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ) (M : ℕ), 1 < M →
      let H := M*(1+Real.log M)
      |(∫ t in A..A+H, ‖Zeta.xiCriticalPolynomial M t‖^2) -
        H*((Real.log M)^4/(4*Real.pi^2)+Moment.divisorSquareCubicCoeff*(Real.log M)^3)| ≤
          C*H*(1+Real.log M)^2 := by
  obtain ⟨C,hC,h⟩ := Zeta.xiCriticalPolynomial_mean_two_terms
  exact ⟨C,hC,fun A M hM => h A _ M hM le_rfl⟩

/-- The right-hand shift has no growing exponential factor. -/
theorem layer4_divisor_right_shift_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ) (M : ℕ), z ≤ 0 → 1 < M →
      |coefficientEnergy (Finset.Icc 1 M)
        (verticalCoefficients Zeta.zetaSquareCoefficient ((1-z/Real.log M)/2)) -
        Zeta.shiftedDivisorMain M z| ≤ C*(1+Real.log M)^2 := by
  obtain ⟨C,hC,h⟩ := Zeta.shiftedDivisorEnergy_asymptotic
  refine ⟨C,hC,fun z M hz hM => ?_⟩
  simpa only [max_eq_right (Real.exp_le_one_iff.mpr hz),mul_one,Zeta.divisorShift] using h z M hM

/-- The first positive shift has no loss in the logarithm of the shift. -/
theorem layer4_divisor_successor_consumer (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 (N-1), (n.divisors.card : ℝ)*((n+1).divisors.card : ℝ)) ≤
      8*N*(1+Real.log N)^2 := by
  simpa using Moment.shifted_divisor_correlation hN (show 0 < 1 by decide)

/-- The two lengths may both equal the polynomial cutoff. -/
theorem layer4_divisor_double_mean_boundary_consumer :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (A : ℝ), 1 ≤ N →
      |(∫ s in (0 : ℝ)..N, ∫ t in A..A+N, ‖Zeta.xiCriticalPolynomial N (t+s)‖^2) -
        (N : ℝ)^2*((Real.log N)^4/(4*Real.pi^2) + Moment.divisorSquareCubicCoeff*(Real.log N)^3)| ≤
          K*(N : ℝ)^2*(1+Real.log N)^2 := by
  obtain ⟨K,hK,h⟩ := Zeta.xiCriticalPolynomial_double_mean_two_terms
  refine ⟨K,hK,fun N A hN => ?_⟩
  simpa only [sq] using h N A N N hN (by positivity) (by positivity) (by rw [sq])

/-- The first coefficient has residue one and a left-line mean-square saving. -/
theorem layer4_xi_singleton_residue_mean_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫ t in Set.Icc (T/2) T, ‖Zeta.xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*Complex.I) 1-1‖^2) ≤
      C*(1+T)*√(1/T) := by
  obtain ⟨C,hC,h⟩ := Zeta.xiFiniteSquare_left_error_mean
  refine ⟨C,hC,?_⟩
  intro T hT
  have he : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hp (t : ℝ) : Moment.subsetPolynomial (Finset.Icc 1 1)
      (verticalCoefficients Zeta.zetaSquareCoefficient (1/2)) t = 1 := by
    simp [Moment.subsetPolynomial,exponentialSum,verticalCoefficients,realPhase]
  have hh := h 1 T hT (Finset.Icc 1 1) (fun _ hn => hn)
  simp_rw [hp] at hh
  simpa [he,coefficientEnergy,verticalCoefficients] using hh

/-- The exact fourth-moment coefficient survives restricting to natural heights. -/
theorem layer4_ingham_fourth_moment_integer_consumer :
    Tendsto (fun N : ℕ => (∫ t : ℝ in 0..(N : ℝ),
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/((N : ℝ)*(Real.log N)^4))
      atTop (𝓝 (1/(2*Real.pi^2))) := by
  simpa only [Function.comp_def] using
    Zeta.zeta_fourth_moment_ingham_limit.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

/-- The quantitative fourth-moment bound includes its endpoint at height two. -/
theorem layer4_ingham_fourth_moment_height_two_consumer :
    ∃ C : ℝ, 0 < C ∧
      |(∫ t : ℝ in 0..2, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)-
        2*(Real.log 2)^4/(2*Real.pi^2)| ≤ 2*C*(1+Real.log 2)^3 := by
  obtain ⟨C,hC,h⟩ := Zeta.zeta_fourth_moment_ingham_cubic_remainder
  exact ⟨C,hC,by simpa only [mul_comm C (2 : ℝ)] using h 2 le_rfl⟩

/-- An explicit shrinking relative window retains the exact fourth-moment coefficient. -/
theorem layer4_fourth_moment_log_quarter_window_consumer :
    let H := fun T : ℝ => T/(Real.log T)^(1/4 : ℝ)
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2))) := by
  dsimp only
  apply Zeta.tendsto_zeta_fourth_moment_short_interval_log_window (ε := 1/4) (by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hlog
  rw [show (1/2 : ℝ)-1/4 = 1/4 by norm_num]
  exact ⟨le_rfl,div_le_self hT (Real.one_le_rpow hlog (by norm_num))⟩

/-- A window below the previous square-root logarithm threshold retains the exact fourth-moment coefficient. -/
theorem layer4_fourth_moment_log_three_quarters_window_consumer :
    let H := fun T : ℝ => T/(Real.log T)^(3/4 : ℝ)
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2))) := by
  dsimp only
  apply Zeta.tendsto_zeta_fourth_moment_log_window_cubic (ε := 1/4) (by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hlog
  rw [show (1 : ℝ)-1/4 = 3/4 by norm_num]
  exact ⟨le_rfl,div_le_self hT (Real.one_le_rpow hlog (by norm_num))⟩

/-- The positive measure bound gives an actual large zeta value on each high dyadic interval. -/
theorem layer4_large_zeta_value_on_dyadic_interval_consumer :
    ∀ᶠ T : ℝ in atTop, ∃ t ∈ Set.Icc T (2*T),
      Real.log T/4 ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2 := by
  obtain ⟨c,T₀,hc,hT₀,h⟩ := Zeta.zeta_short_interval_large_value_measure_log_window
  filter_upwards [eventually_ge_atTop T₀,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
  have hTp : 0 < T := by linarith only [hT₀.trans hT]
  have hroot : 1 ≤ √(Real.log T) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hv := h T T hT (div_le_self hTp.le hroot) le_rfl
  have hvp : 0 < Zeta.zetaShortIntervalLargeValueMeasure T T :=
    (show 0 < c*T/(Real.log T)^2 by positivity).trans_le hv
  have hs : {t ∈ Set.Icc T (T+T) | Real.log T/4 ≤
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2}.Nonempty := by
    apply Set.nonempty_iff_ne_empty.2
    intro he
    rw [Zeta.zetaShortIntervalLargeValueMeasure,he,measureReal_empty] at hvp
    exact (lt_irrefl (0 : ℝ)) hvp
  obtain ⟨t,ht,hv⟩ := hs
  exact ⟨t,by simpa only [two_mul] using ht,hv⟩

/-- At the inverse-log endpoint the measure bound loses three
logarithms relative to the initial height. -/
theorem layer4_large_values_inverse_log_consumer :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
      c*T/(Real.log T)^3 ≤ Zeta.zetaShortIntervalLargeValueMeasure T (D*T/Real.log T) := by
  obtain ⟨c,D,hc,hD,h⟩ := Zeta.zeta_short_interval_large_value_measure_inverse_log
  have hd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨c*D,D,mul_pos hc hd,hD,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop D]
    with T ht hl
  have hp : 0 < Real.log T := hd.trans_le hl
  have hhi : D*T/Real.log T ≤ T := (div_le_iff₀ hp).2
    ((mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ T)).trans_eq (mul_comm _ _))
  apply le_trans _ (h T _ ht (hD.trans hl) (by rw [div_mul_cancel₀ _ hp.ne']) hhi)
  exact le_of_eq (by ring)

/-- A continuous weight with a corner at the midpoint gives a quarter of
the unweighted limit, without differentiability at the corner. -/
theorem layer4_fourth_moment_corner_weight_consumer {H : ℝ → ℝ}
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hSize : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ x : ℝ in 0..1,
      |x-1/2| * ‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*Complex.I)‖^4)/(Real.log T)^4)
      atTop (𝓝 (1/(8*Real.pi^2))) := by
  let w : ℝ → ℝ := fun x => |x-1/2|
  have hw : Continuous w := (continuous_id.sub continuous_const).abs
  have hId (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume a b :=
    continuous_id.intervalIntegrable a b
  have hLeft : (∫ x : ℝ in 0..1/2, w x) = 1/8 := by
    calc
      _ = ∫ x : ℝ in 0..1/2, 1/2-x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        change |x-1/2| = 1/2-x
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub]
      _ = _ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hId 0 (1/2)),integral_id,intervalIntegral.integral_const]
        norm_num [smul_eq_mul]
  have hRight : (∫ x : ℝ in 1/2..1, w x) = 1/8 := by
    calc
      _ = ∫ x : ℝ in 1/2..1, x-1/2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact abs_of_nonneg (sub_nonneg.mpr hx.1)
      _ = _ := by
        rw [intervalIntegral.integral_sub (hId (1/2) 1)
          intervalIntegrable_const,integral_id,intervalIntegral.integral_const]
        norm_num [smul_eq_mul]
  have hMass : (∫ x : ℝ in 0..1, w x) = 1/4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable 0 (1/2)) (hw.intervalIntegrable (1/2) 1),hLeft,hRight]
    norm_num
  have h := Zeta.tendsto_zeta_fourth_moment_continuous_short_interval_inverse_log hw hH hSize
  rw [hMass,show 1/(2*Real.pi^2)*(1/4) = 1/(8*Real.pi^2) by ring] at h
  exact h

/-- At the threshold `(log T)^2`, the fourth moment keeps its exact limit
on a set occupying at most `2/log T` of the interval. -/
theorem layer4_fourth_moment_thin_set_consumer {H : ℝ → ℝ}
    (hH : ∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T)
    (hSize : Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0)) :
    let S := fun T : ℝ => {t ∈ Set.Icc T (T+H T) | (Real.log T)^2 ≤
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2}
    Tendsto (fun T : ℝ => (∫ t in S T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2))) ∧
    (∀ᶠ T : ℝ in atTop, volume.real (S T) ≤ 2*H T/Real.log T) := by
  dsimp only
  constructor
  · simpa only [show (3 : ℝ)-1=(2 : ℕ) by norm_num,Real.rpow_natCast] using
      Zeta.tendsto_zeta_fourth_moment_above_log_power_inverse_log (δ := 1) zero_lt_one hH hSize
  · simpa only [show (3 : ℝ)-1=(2 : ℕ) by norm_num,Real.rpow_natCast,
        show (1 : ℝ)-2= -1 by norm_num,Real.rpow_neg_one,← div_eq_mul_inv] using
      Zeta.eventually_zeta_fourth_moment_above_log_power_measure_le_inverse_log 1 hH hSize

/-- The derivative saves an inverse height on the imaginary contour
away from the origin, where the real part of the contour point is zero. -/
theorem layer4_xi_imaginary_axis_kernel_derivative_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖deriv (fun y : ℝ => Zeta.xiMellinKernel ((1/2 : ℂ)+(y : ℂ)*Complex.I) Complex.I) t‖ ≤
        C/(1+|t|) := by
  obtain ⟨C,hC,h⟩ := Zeta.xiMellinKernel_vertical_deriv_bound
  have hG := Moment.momentGaussian_pos 1
  refine ⟨C*Moment.momentGaussian 1,mul_pos hC hG,fun t => ?_⟩
  have he := h t 0 1 (by norm_num) (by norm_num) (by simp)
  simpa only [Complex.ofReal_zero,Complex.ofReal_one,one_mul,zero_add,Real.rpow_zero,
    mul_one,div_mul_eq_mul_div] using he

/-- At equal endpoints the right-line mask and both parts of its budget vanish. -/
theorem layer4_xi_right_empty_consumer (M : ℕ) :
    dirichletIndexEnergy M (fun n => if n ∈ Finset.Ioc M M then
      verticalCoefficients Zeta.zetaSquareCoefficient (1/2+1) n else 0) = 0 := by
  rw [dirichletIndexEnergy_mask M (Finset.Ioc M M) (by simp)]
  simp

/-- Doubling the unreflected mean recovers the full shell main coefficient. -/
theorem layer4_xi_smoothed_double_consumer :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      |2*(∫ t : ℝ in T/2..T, ‖Zeta.xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2)-
        T*(Real.log T)^4/(4*Real.pi^2)| ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨C,T₀,hC,hT₀,h⟩ := Zeta.xiSmoothedZetaSquare_shell_remainder
  refine ⟨2*C,T₀,by positivity,hT₀,fun T hT => ?_⟩
  rw [show T*(Real.log T)^4/(4*Real.pi^2) = 2*(T*(Real.log T)^4/(8*Real.pi^2)) by ring,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (h T hT) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- A one-term contour head compares to the exact length of the shell. -/
theorem layer4_xi_singleton_head_mean_consumer :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      |(∫ t : ℝ in T/2..T,
        ‖Zeta.xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*Complex.I) 1‖^2)-T/2| ≤
        C*T*(1+Real.log T)^3 := by
  obtain ⟨C,hC,h⟩ := Zeta.abs_integral_xiFiniteHead_mean_sub_critical_le
  refine ⟨C,hC,?_⟩
  intro T hT
  have ht : (1 : ℝ) ≤ T := hT
  have h' := h 1 T hT le_rfl (by simpa only [Nat.cast_one] using ht)
  have he : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hp (t : ℝ) : Zeta.xiCriticalPolynomial 1 t = 1 := by
    simp [Zeta.xiCriticalPolynomial,Moment.subsetPolynomial,exponentialSum,
      verticalCoefficients,realPhase]
  simp_rw [he,Finset.sum_singleton,hp,norm_one,one_pow] at h'
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,show T-T/2=T/2 by ring] at h'
  exact h'

open scoped ComplexConjugate in
/-- The phase at zero is one, so the reflected value is real. -/
theorem layer4_xi_reflected_at_zero_consumer (M : ℕ) :
    (Zeta.xiReflectedPolynomial M 0).im = 0 := by
  have hγ : Complex.Gammaℝ (1/2 : ℂ) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hconj : conj (Complex.Gammaℝ (1/2 : ℂ)) = Complex.Gammaℝ (1/2 : ℂ) := by
    rw [← Complex.Gammaℝ_conj,map_div₀,map_one,map_ofNat]
  have hp : Zeta.xiCriticalPhase 0 = 1 := by
    simp only [Zeta.xiCriticalPhase,Complex.ofReal_zero,zero_mul,add_zero,hconj,div_self hγ,one_pow]
  simp [Zeta.xiReflectedPolynomial,hp]

end Legendre.Tests
