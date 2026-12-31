/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Literature.Comparators

/-!
# Layer 0--5 coverage and exponent guards

An implication with an open density estimate as input is a comparison bridge,
not a proof of that estimate. The completed classical PNT scale is explicitly
kept separate from any fixed sublinear prime-gap exponent.
-/

@[expose] public section
namespace Legendre.Literature
open Filter Set Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction.Moebius

/-- Exactly the analytic properties supplied by completed Layer 2. -/
def ZetaFoundationBenchmark : Prop :=
  AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) ∧
  (∀ s : ℂ, completedRiemannZeta (1-s) = completedRiemannZeta s) ∧
  (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0) ∧
  (∀ s : ℂ, 3 ≤ |s.im| → 1-1/(2000000*Real.log |s.im|) < s.re →
    riemannZeta s ≠ 0)

theorem layer2_comparator : ZetaFoundationBenchmark :=
  ⟨Zeta.analytic_off_pole,Zeta.completed_functional_equation,
    fun _ hs h1 => Zeta.nonvanishing hs h1,
    fun _ ht hs => Zeta.riemannZeta_ne_zero_of_explicit_log_region ht hs⟩

theorem layer3_comparator : ClassicalPNTError := PNT.pnt_eventual_bound

theorem layer4_fourth_moment_log_four_comparator : ZetaFourthMoment :=
  Zeta.zeta_fourth_moment_log_four

/-- The leading coefficient in Ingham's critical-line fourth-moment asymptotic. -/
def InghamFourthMomentMainTerm : Prop :=
  Tendsto (fun T : ℝ => (∫ t : ℝ in 0..T,
    ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/(T*(Real.log T)^4))
    atTop (𝓝 ((1 : ℝ)/(2*Real.pi^2)))

theorem layer4_ingham_fourth_moment_main_term_comparator : InghamFourthMomentMainTerm :=
  Zeta.zeta_fourth_moment_ingham_limit

/-- Ingham's leading fourth-moment term with the uniform seven-halves log error. -/
def InghamFourthMomentRemainder : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    |(∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)-
      T*(Real.log T)^4/(2*Real.pi^2)| ≤ C*T*(1+Real.log T)^(7/2 : ℝ)

theorem layer4_ingham_fourth_moment_remainder_comparator : InghamFourthMomentRemainder :=
  Zeta.zeta_fourth_moment_ingham_remainder

/-- Ingham's fourth-moment main term with the cubic logarithmic error. -/
def InghamFourthMomentCubicRemainder : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    |(∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)-
      T*(Real.log T)^4/(2*Real.pi^2)| ≤ C*T*(1+Real.log T)^3

theorem layer4_ingham_cubic_remainder_comparator : InghamFourthMomentCubicRemainder :=
  Zeta.zeta_fourth_moment_ingham_cubic_remainder

/-- The exact leading coefficient on moving critical-line intervals at a
fixed logarithmic margin above the remainder scale. -/
def InghamFourthMomentShortInterval : Prop :=
  ∀ (H : ℝ → ℝ) (ε : ℝ), 0 < ε →
    (∀ᶠ T : ℝ in atTop, T/(Real.log T)^(1/2-ε) ≤ H T ∧ H T ≤ T) →
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2)))

theorem layer4_fourth_moment_short_interval_comparator : InghamFourthMomentShortInterval :=
  fun _ _ => Zeta.tendsto_zeta_fourth_moment_short_interval_log_window

/-- The exact leading coefficient on moving critical-line intervals at a
fixed logarithmic margin above the remainder scale. -/
def InghamFourthMomentCubicWindow : Prop :=
  ∀ (H : ℝ → ℝ) (ε : ℝ), 0 < ε →
    (∀ᶠ T : ℝ in atTop, T/(Real.log T)^(1-ε) ≤ H T ∧ H T ≤ T) →
    Tendsto (fun T : ℝ => (∫ t : ℝ in T..T+H T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/
      (H T*(Real.log T)^4)) atTop (𝓝 (1/(2*Real.pi^2)))

theorem layer4_fourth_moment_cubic_window_comparator : InghamFourthMomentCubicWindow :=
  fun _ _ => Zeta.tendsto_zeta_fourth_moment_log_window_cubic

/-- A measure bound for large critical-line values in moving intervals. -/
def ZetaShortIntervalLargeValuesBenchmark : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ T H : ℝ, 2 ≤ T → 1 ≤ Real.log T →
    D*T ≤ H*Real.log T → H ≤ T →
    c*H/(Real.log T)^2 ≤
      volume.real {t ∈ Icc T (T+H) |
        Real.log T/4 ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2}

theorem layer4_short_interval_large_values_comparator : ZetaShortIntervalLargeValuesBenchmark :=
  Zeta.zeta_short_interval_large_value_measure_inverse_log

/-- The rescaled fourth moment paired with any fixed continuous test function. -/
def ZetaFourthMomentWindowWeightBenchmark : Prop :=
  ∀ H w : ℝ → ℝ, Continuous w →
    (∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T) →
    Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0) →
    Tendsto (fun T : ℝ => (∫ x : ℝ in 0..1,
      w x*‖riemannZeta ((1/2 : ℂ)+((T+H T*x : ℝ) : ℂ)*Complex.I)‖^4)/(Real.log T)^4)
      atTop (𝓝 ((1/(2*Real.pi^2))*(∫ x : ℝ in 0..1, w x)))

theorem layer4_fourth_moment_window_weight_comparator : ZetaFourthMomentWindowWeightBenchmark :=
  fun _ _ => Zeta.tendsto_zeta_fourth_moment_continuous_short_interval_inverse_log

/-- A vanishing relative measure of high values can carry the full
fourth-moment coefficient on a moving interval. -/
def ZetaFourthMomentConcentrationBenchmark : Prop :=
  ∀ (H : ℝ → ℝ) (δ : ℝ), 0 < δ →
    (∀ᶠ T : ℝ in atTop, 0 < H T ∧ H T ≤ T) →
    Tendsto (fun T : ℝ => (T/H T)*(Real.log T)^(-1 : ℝ)) atTop (𝓝 0) →
    (Tendsto (fun T : ℝ => (∫ t in {t ∈ Icc T (T+H T) |
      (Real.log T)^(3-δ) ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2},
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4)/(H T*(Real.log T)^4))
      atTop (𝓝 (1/(2*Real.pi^2)))) ∧
    (∀ᶠ T : ℝ in atTop, volume.real {t ∈ Icc T (T+H T) |
      (Real.log T)^(3-δ) ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2} ≤
      2*H T*(Real.log T)^(δ-2))

theorem layer4_fourth_moment_concentration_comparator : ZetaFourthMomentConcentrationBenchmark :=
  fun _ δ hδ hH hLength => ⟨
    Zeta.tendsto_zeta_fourth_moment_above_log_power_inverse_log hδ hH hLength,
    Zeta.eventually_zeta_fourth_moment_above_log_power_measure_le_inverse_log δ hH hLength⟩

/-- A height derivative for the signed normalized Mellin kernel. -/
def XiMellinKernelHeightDerivativeBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t c u : ℝ, -(1/4 : ℝ) ≤ c → c ≤ 1 →
    ((c : ℂ)+(u : ℂ)*Complex.I) ≠ 0 →
    ‖deriv (fun y : ℝ => Zeta.xiMellinKernel ((1/2 : ℂ)+(y : ℂ)*Complex.I)
        ((c : ℂ)+(u : ℂ)*Complex.I)) t‖ ≤
      C*(|t|/2+2)^c/(1+|t|)*Real.exp (-(u^2)/4)

theorem layer4_xi_mellin_height_derivative_comparator : XiMellinKernelHeightDerivativeBenchmark :=
  Zeta.xiMellinKernel_vertical_deriv_bound

/-- The finite ξ-contour head has the critical-polynomial mean with a cubic log error. -/
def XiFiniteHeadMeanBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
    |(∫ t : ℝ in T/2..T, ‖∑ n ∈ Finset.Icc 1 M,
        Zeta.xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*Complex.I) n‖^2)-
      (∫ t : ℝ in T/2..T, ‖Zeta.xiCriticalPolynomial M t‖^2)| ≤ C*T*(1+Real.log T)^3

theorem layer4_xi_finite_head_mean_comparator : XiFiniteHeadMeanBenchmark :=
  Zeta.abs_integral_xiFiniteHead_mean_sub_critical_le

/-- Mean square of the complete unreflected smoothed term on a height shell. -/
def XiSmoothedMeanBenchmark : Prop :=
  ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    |(∫ t : ℝ in T/2..T, ‖Zeta.xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2)-
      T*(Real.log T)^4/(8*Real.pi^2)| ≤ C*T*(1+Real.log T)^3

theorem layer4_xi_smoothed_mean_comparator : XiSmoothedMeanBenchmark :=
  Zeta.xiSmoothedZetaSquare_shell_remainder

/-- The proved upper and lower bounds have Ingham's height and logarithm powers. -/
def ZetaFourthMomentOrder : Prop :=
  ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    c*T*(Real.log T)^4 ≤ (∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ∧
    (∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ≤ C*T*(Real.log T)^4

theorem layer4_fourth_moment_order_comparator : ZetaFourthMomentOrder :=
  Zeta.zeta_fourth_moment_order

/-- The harmonic divisor-square diagonal has the Basel-normalized leading term. -/
def HarmonicDivisorSquareMainTerm : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2/(n : ℝ)) -
      (Real.log x)^4/(4*Real.pi^2)| ≤ C*(1+Real.log x)^3

theorem layer4_harmonic_divisor_square_main_term_comparator : HarmonicDivisorSquareMainTerm :=
  Density.Moment.abs_harmonicDivisorSquare_sub_log_main_le

/-- Both arithmetic coefficients, including the square-scale correction. -/
def HarmonicDivisorSquareTwoTerms : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2/(n : ℝ)) -
      ((Real.log x)^4/(4*Real.pi^2) +
        ((2*Real.eulerMascheroniConstant/3 +
          8*(4*Real.pi^2)⁻¹*(∑' d : ℕ, Real.log d/(d : ℝ)^2))/(Real.pi^2/6))*
        (Real.log x)^3)| ≤ C*(1+Real.log x)^2

theorem layer4_harmonic_two_terms_comparator : HarmonicDivisorSquareTwoTerms :=
  Density.Moment.abs_harmonicDivisorSquare_sub_two_terms

/-- Uniform over all bounded ratios, including the empty band. -/
def HarmonicDivisorSquareBand : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ x c : ℝ, 1 ≤ x → 1 ≤ c → c ≤ R →
    |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊c*x⌋₊, (n.divisors.card : ℝ)^2/n) -
      Real.log c/Real.pi^2*Real.log x^3| ≤ C*(1+Real.log x)^2

theorem layer4_harmonic_band_comparator : HarmonicDivisorSquareBand :=
  fun _ hR => Density.Moment.harmonicDivisorSquare_band hR

/-- The same error constant works on both sides of the harmonic exponent. -/
def DivisorSquarePowerIntegral : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q x : ℝ, 1 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2*(n : ℝ)^(q-1)) -
      (∫ t in (1 : ℝ)..x, t^(q-1)*((Real.log t)^3/Real.pi^2+
        3*Density.Moment.divisorSquareCubicCoeff*(Real.log t)^2))| ≤
      C*max (x^q) 1*(1+Real.log x)^2

theorem layer4_divisor_power_integral_comparator : DivisorSquarePowerIntegral :=
  Density.Moment.abs_divisorSquare_power_sum_sub_integral

/-- The displacement, both Mellin integrals and the interval length
condition are explicit in this comparison. -/
def ShiftedDivisorPolynomialMean : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z A H : ℝ) (M : ℕ), 1 < M → M*(1+Real.log M) ≤ H →
    |(∫ t in A..A+H, ‖Density.dirichletPolynomial M
      (Density.verticalCoefficients Zeta.zetaSquareCoefficient ((1-z/Real.log M)/2)) t‖^2) -
      H*((Real.log M)^4/Real.pi^2*(∫ u in (0 : ℝ)..1, Real.exp (z*u)*u^3) +
        3*Density.Moment.divisorSquareCubicCoeff*(Real.log M)^3*
          (∫ u in (0 : ℝ)..1, Real.exp (z*u)*u^2))| ≤
      C*max (Real.exp z) 1*H*(1+Real.log M)^2

theorem layer4_shifted_divisor_mean_comparator : ShiftedDivisorPolynomialMean :=
  Zeta.shiftedDivisorPolynomial_mean_two_terms

/-- Both divisor arguments stay in the initial segment. -/
def ShiftedDivisorCorrelation : Prop :=
  ∀ N h : ℕ, 1 ≤ N → 0 < h →
    (∑ n ∈ Finset.Icc 1 (N-h), (n.divisors.card : ℝ)*((n+h).divisors.card : ℝ)) ≤
      8*N*(1+Real.log h)*(1+Real.log N)^2

theorem layer4_shifted_divisor_correlation_comparator : ShiftedDivisorCorrelation :=
  fun _ _ hN hh => Density.Moment.shifted_divisor_correlation hN hh

/-- Smoothing by a second interval preserves both explicit arithmetic terms. -/
def CriticalDivisorDoubleMean : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (A H R : ℝ), 1 ≤ N → 0 ≤ H → 0 ≤ R → (N : ℝ)^2 ≤ H*R →
    |(∫ s in (0 : ℝ)..R, ∫ t in A..A+H, ‖Density.dirichletPolynomial N
      (Density.verticalCoefficients Zeta.zetaSquareCoefficient (1/2)) (t+s)‖^2) -
      H*R*((Real.log N)^4/(4*Real.pi^2) + Density.Moment.divisorSquareCubicCoeff*(Real.log N)^3)| ≤
        K*(H*R)*(1+Real.log N)^2

theorem layer4_critical_divisor_double_mean_comparator : CriticalDivisorDoubleMean :=
  Zeta.xiCriticalPolynomial_double_mean_two_terms

/-- The normalized contour admits a short divisor-polynomial approximation
with a length-dependent error and the actual omitted coefficient energy. -/
def XiShortDivisorApproximation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
    1 ≤ Real.log N → 10*T ≤ N → (N : ℝ) ≤ 16*T →
    IntegrableOn (fun t : ℝ => ‖Zeta.xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*Complex.I) -
      Zeta.xiCriticalPolynomial M t‖^2) (Icc (T/2) T) ∧
    (∫ t in Icc (T/2) T, ‖Zeta.xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*Complex.I) -
      Zeta.xiCriticalPolynomial M t‖^2) ≤
      C*T*(√((M : ℝ)/T)*Zeta.xiCriticalEnergy (Finset.Icc 1 M)+
        Zeta.xiCriticalEnergy (Finset.Ioc M N)+(1+Real.log N)^3)

theorem layer4_xi_short_divisor_polynomial_comparator : XiShortDivisorApproximation :=
  Zeta.xiSmoothedZetaSquare_short_polynomial_mean

theorem layer4_fourth_moment_log_six_comparator : ZetaFourthMomentLogSix :=
  Zeta.zeta_fourth_moment_positive_log_six

theorem layer4_fourth_moment_exponent_comparator : ZetaFourthMomentExponent :=
  Zeta.zeta_fourth_moment_epsilon

/-- This rejects an invalid *bound comparison*, not the possibility of a stronger theorem. -/
theorem layer3_no_fixed_power_comparator (c θ : ℝ) (hθ : θ < 1) :
    ¬PNT.classicalError c =O[atTop] (fun x : ℝ => x^θ) :=
  PNT.classicalError_not_isBigO_rpow c hθ

/-- The completed mean-square estimate has length exponent one and no log loss. -/
def LinearMeanSquareBenchmark : Prop :=
  ∀ N : ℕ, ∀ a : ℕ → ℂ, ∀ A B : ℝ,
    |(∫ t : ℝ in A..B, ‖Density.dirichletPolynomial N a t‖^2)-
      (B-A)*Density.coefficientEnergy (Finset.Icc 1 N) a| ≤
        2*Real.pi*(N : ℝ)*Density.coefficientEnergy (Finset.Icc 1 N) a

theorem layer4_mean_comparator : LinearMeanSquareBenchmark :=
  Density.abs_integral_dirichletPolynomial_sub_diagonal_le_linear

/-- The leading Hardy--Littlewood second-moment asymptotic on the critical line. -/
def HardyLittlewoodSecondMoment : Prop :=
  Tendsto (fun T : ℝ => (∫ t : ℝ in 0..T,
    ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2)/(T*Real.log T)) atTop (𝓝 1)

/-- The leading term also has a uniform quantitative error for all T ≥ 2. -/
def ZetaSecondMomentError : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    |(∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2)-T*Real.log T| ≤
      C*T*√(1+Real.log T)

theorem layer4_hardy_littlewood_second_moment_comparator :
    HardyLittlewoodSecondMoment ∧ ZetaSecondMomentError :=
  ⟨Zeta.zeta_second_moment_tendsto_one,Zeta.zeta_second_moment_main_term⟩

/-- A linear remainder in the critical-line second moment. -/
def ZetaSecondMomentLinearError : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    |(∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^2)-T*Real.log T| ≤ C*T

theorem layer4_zeta_second_moment_linear_error_comparator : ZetaSecondMomentLinearError :=
  Zeta.zeta_second_moment_linear_error

/-- Finite truncation at or beyond the ordinate retains the exact pole term. -/
def ZetaFiniteEulerSharpBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, 0 < s.re → s.re ≤ 1 →
    s ≠ 1 → |s.im| ≤ N →
    ‖riemannZeta s-(∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-s))-
      (N : ℂ)^(1-s)/(s-1)‖ ≤ C*(N : ℝ)^(-s.re)

theorem layer4_zeta_finite_euler_sharp_comparator : ZetaFiniteEulerSharpBenchmark :=
  Zeta.norm_riemannZeta_sub_finite_euler_le_cutoff_power

/-- Whole-line cubic-weight fourth moment, including actual integrability. -/
def WeightedFourthMomentBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    Integrable (fun t : ℝ => Density.Moment.momentHeightWeight T t*
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ∧
    (∫ t : ℝ, Density.Moment.momentHeightWeight T t*
      ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖^4) ≤ C*T*(Real.log T)^6

theorem layer4_weighted_moment_comparator : WeightedFourthMomentBenchmark :=
  Density.Moment.weighted_zeta_fourth_moment

/-- A proved actual-zero detector, with its numerical range visible. -/
def CompensatedDetectorBenchmark : Prop :=
  ∀ X : ℕ, 1 ≤ X → ∀ σ t T Y : ℝ, 1/2 < σ → σ ≤ 1 →
    64 ≤ T → T ≤ |t| → (X : ℝ) ≤ 4*T → 4 ≤ Y → Y ≤ T^2 →
    riemannZeta ((σ : ℂ)+(t : ℂ)*Complex.I) = 0 →
    (1/16 : ℝ) ≤ ‖Density.Detector.Smooth.detectorTail X ((σ : ℂ)+(t : ℂ)*Complex.I) Y‖ ∨
      (1/16 : ℝ) ≤ ‖Density.Detector.Smooth.detectorCriticalIntegral X ((σ : ℂ)+(t : ℂ)*Complex.I) Y‖

theorem layer4_compensated_detector_comparator : CompensatedDetectorBenchmark := by
  intro X hX σ t T Y hσ hσ1 hT ht hXT hY hY2 hz
  have hs : (σ : ℂ)+(t : ℂ)*Complex.I ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    rw [hh] at ht
    norm_num at ht
    linarith
  exact Density.Detector.Smooth.detector_high_zero_dichotomy X hX hs hz
    (by simpa using hσ) (by simpa using hσ1) hT (by simpa using ht) hXT hY hY2

/-- Both detector branches on one shell, with the fifth logarithmic power. -/
def InghamShellLogFiveBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 128 ≤ T → 1/2 < σ → σ ≤ 1 →
    1/Real.log T ≤ σ-1/2 → ∀ {ι : Type*} (S : Finset ι) (t β : ι → ℝ),
    (∀ i ∈ S, T/2 ≤ |t i| ∧ |t i| ≤ T) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
    (∀ i ∈ S, σ ≤ β i ∧ β i ≤ 1 ∧ riemannZeta ((β i : ℂ)+(t i : ℂ)*Complex.I) = 0) →
    (S.card : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(Real.log T)^5

theorem layer4_ingham_shell_log_five_comparator : InghamShellLogFiveBenchmark := by
  unfold InghamShellLogFiveBenchmark
  simpa only [Density.Moment.balancedDensityExponent] using
    Density.Moment.separated_high_shell_density_log_five

/-- Cumulative Ingham density with logarithmic losses and analytic multiplicities. -/
def InghamLogarithmicDensityBenchmark : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1/2 : ℝ) 1, ∀ T : ℝ, 2 ≤ T →
    (Zeta.zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(Real.log T)^7) ∧
  (∀ τ : ℝ, τ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1/2 : ℝ) τ, ∀ T : ℝ, 2 ≤ T →
    (Zeta.zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(Real.log T)^6) ∧
  (∀ τ : ℝ, τ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1/2 : ℝ) τ, ∀ T : ℝ, 2 ≤ T →
    (Zeta.zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(Real.log T)^5) ∧
  (∀ α τ : ℝ, 1/2 < α → τ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc α τ, ∀ T : ℝ, 2 ≤ T →
    (Zeta.zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(Real.log T)^4)

theorem layer4_ingham_logarithmic_density_comparator : InghamLogarithmicDensityBenchmark := by
  unfold InghamLogarithmicDensityBenchmark
  exact ⟨Zeta.ingham_density_log_seven, Zeta.ingham_density_log_six_away_one,
    Zeta.ingham_density_log_five_away_one, Zeta.ingham_density_log_four_middle⟩

/-- The historical fifth-log bound, uniform on the entire closed strip. -/
def InghamUniformLogFiveBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1/2 : ℝ) 1, ∀ T : ℝ, 2 ≤ T →
    (Zeta.zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(Real.log T)^5

theorem layer4_ingham_uniform_log_five_comparator : InghamUniformLogFiveBenchmark :=
  Zeta.ingham_density_log_five

/-- Cubic height weighting preserves the fourth logarithm on the whole line. -/
def SharpWeightedFourthMomentBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    Integrable (fun v : ℝ => Density.Moment.momentHeightWeight T v*
      ‖riemannZeta ((1/2 : ℂ)+(v : ℂ)*Complex.I)‖^4) ∧
    (∫ v : ℝ, Density.Moment.momentHeightWeight T v*
      ‖riemannZeta ((1/2 : ℂ)+(v : ℂ)*Complex.I)‖^4) ≤ C*T*(Real.log T)^4

theorem layer4_sharp_weighted_fourth_moment_comparator : SharpWeightedFourthMomentBenchmark :=
  Density.Moment.weighted_zeta_fourth_moment_log_four

/-- Balanced integral branch with its real-part gap left explicit. -/
def InghamIntegralGapBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 2 ≤ T → 1/2 < σ → σ ≤ 1 →
    ∃ X : ℕ, 1 ≤ X ∧ T ≤ X ∧ (X : ℝ) ≤ 2*T ∧
    ∀ {ι : Type*} (S : Finset ι) (β t : ι → ℝ),
    (∀ i ∈ S, |t i| ≤ T) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
    (∀ i ∈ S, β i ∈ Icc σ 1) →
    (∀ i ∈ S, (1/16 : ℝ) ≤ ‖Density.Detector.Smooth.detectorCriticalIntegral X
      ((β i : ℂ)+(t i : ℂ)*Complex.I) (T^(3/(2*(2-σ))))‖) →
    (S.card : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(1/(σ-1/2))^(4/3 : ℝ)*(Real.log T)^2

theorem layer4_ingham_integral_gap_comparator : InghamIntegralGapBenchmark := by
  unfold InghamIntegralGapBenchmark
  exact Density.Moment.integral_alternative_balanced_fourth_moment_by_gap

/-- Fifth-log Ingham bound on an explicit shrinking strip and in the zero-free range. -/
def InghamShrinkingStripBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1/2 : ℝ) 1, ∀ T : ℝ, 2 ≤ T →
    (σ ≤ 9/10 ∨ 55*Real.log (1+Real.log T) ≤ (1-σ)*Real.log T ∨
      (1-σ)*Real.log T ≤ 1/4000000) →
    (Zeta.zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(2-σ))*(Real.log T)^5

theorem layer4_ingham_shrinking_strip_comparator : InghamShrinkingStripBenchmark :=
  Zeta.ingham_density_log_five_shrinking_strip

/-- Local Jensen comparison for the literal mollified zeta second moment. -/
def MollifiedJensenDensityBenchmark : Prop :=
  ∀ X : ℕ, 1 ≤ X → ∀ δ : ℝ, 0 < δ → ∀ c : ℂ, 1+2*δ ≤ c.re →
    2*(2+δ⁻¹)^2 ≤ (X : ℝ)^δ → ∀ r R : ℝ, 0 < r → r < R →
    (1 : ℂ) ∉ Metric.closedBall c R →
    ∀ S : Finset ℂ, (∀ z ∈ S, z ∈ Metric.closedBall c r) →
    (∑ z ∈ S, (Zeta.zeroMultiplicity z : ℝ)) ≤
      (Real.circleAverage (fun z => ‖riemannZeta z*
        Density.Detector.finiteSeries (μ : ArithmeticFunction ℂ) X z-1‖^2) c R+
        Real.log 2)/Real.log (R/r)

theorem layer4_mollified_jensen_density_comparator : MollifiedJensenDensityBenchmark :=
  Zeta.sum_zeta_multiplicity_le_mollified_circle_near_one_center

/-- Near-one Jensen comparison from a uniform vertical mollified second moment. -/
def MollifiedVerticalDensityBenchmark : Prop :=
  ∀ X : ℕ, 1 ≤ X → ∀ δ U V M : ℝ, 0 < δ → 6*δ < U → U ≤ V →
    2*(2+δ⁻¹)^2 ≤ (X : ℝ)^δ →
    (∀ a ∈ Icc (1-3*δ) (1+7*δ),
      (∫ t in Icc (U-6*δ) (V+6*δ),
        ‖riemannZeta ((a : ℂ)+(t : ℂ)*Complex.I)*
          Density.Detector.finiteSeries (μ : ArithmeticFunction ℂ) X
            ((a : ℂ)+(t : ℂ)*Complex.I)-1‖^2) ≤ M) →
    (Zeta.zeroDensityCount (1-δ) V : ℝ) ≤ (Zeta.zeroDensityCount (1-δ) U : ℝ) +
      (M + (4/3 : ℝ)*(V-U+2*δ)*((X : ℝ)^(-δ)*(2+δ⁻¹)^2)^2) /
        (2*δ*Real.log (5/4))

theorem layer4_mollified_vertical_density_comparator : MollifiedVerticalDensityBenchmark :=
  fun X hX _ _ _ _ => Zeta.zeroDensityCount_le_mollified_vertical_near_one X hX

/-- Finite-energy comparison with independent choices of gap and center offset. -/
def MollifiedFiniteEnergyDensityBenchmark : Prop :=
  ∀ X N : ℕ, 1 ≤ X → X ≤ N → ∀ δ η U V : ℝ, 0 < δ → 0 < η → δ+2*η < 1 →
    δ+5*η < U → U ≤ V → 2*(2+η⁻¹)^2 ≤ (X : ℝ)^η →
    (Zeta.zeroDensityCount (1-δ) V : ℝ) ≤ (Zeta.zeroDensityCount (1-δ) U : ℝ) +
      (Density.Detector.mollifiedVerticalBound X N (1-δ-2*η) (1+δ+6*η) (U-(δ+5*η)) (V+(δ+5*η)) +
        (4/3 : ℝ)*(V-U+2*η)*((X : ℝ)^(-η)*(2+η⁻¹)^2)^2) /
        (2*η*Real.log ((δ+4*η)/(δ+3*η)))

theorem layer4_mollified_finite_energy_density_comparator : MollifiedFiniteEnergyDensityBenchmark :=
  fun _ _ hX hXN _ _ _ _ => Zeta.zeroDensityCount_le_mollified_finite_energy_offset hX hXN

/-- Weighted dyadic comparison, retaining the off-diagonal cost of each block. -/
def MollifiedDyadicDensityBenchmark : Prop :=
  ∀ X N J : ℕ, 1 ≤ X → X ≤ N → N ≤ 2^J → ∀ δ η U V : ℝ, 0 < δ → 0 < η →
    δ+2*η < 1 → δ+5*η < U → U ≤ V → 2*(2+η⁻¹)^2 ≤ (X : ℝ)^η →
    ∀ w : ℕ → ℝ, (∀ j ∈ Finset.range J, 0 < w j) →
    let α := 1-δ-2*η
    let β := 1+δ+6*η
    let A := U-(δ+5*η)
    let B := V+(δ+5*η)
    let M := 2*Density.Detector.detectorDyadicMeanBound X J α (B-A) w +
      2*(B-A)*(Density.Detector.mollifiedEulerErrorBound X N α β A B)^2
    let C := (V-U+2*η)*((X : ℝ)^(-η)*(2+η⁻¹)^2)^2
    (Zeta.zeroDensityCount (1-δ) V : ℝ) ≤ (Zeta.zeroDensityCount (1-δ) U : ℝ) +
      (M + (4/3 : ℝ)*min M C) /
        (2*η*Real.log ((δ+4*η)/(δ+3*η)))

theorem layer4_mollified_dyadic_density_comparator : MollifiedDyadicDensityBenchmark :=
  fun _ _ _ hX hXN hN _ _ _ _ => Zeta.zeroDensityCount_le_mollified_dyadic_energy hX hXN hN

/-- Translated Dirichlet mean square with index-weighted off-diagonal cost. -/
def LocalLengthMeanSquareBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ (a : ℕ → ℂ) (T u : ℝ), 1 ≤ T →
    (∫ t in Icc (u-T) (u+T), ‖Density.dirichletPolynomial N a t‖^2) ≤
      C*∑ n ∈ Finset.Icc 1 N, (T+(n : ℝ))*‖a n‖^2

theorem layer4_local_length_mean_square_comparator : LocalLengthMeanSquareBenchmark := by
  obtain ⟨C,hC,hbound⟩ := Density.Moment.integral_subsetPolynomial_norm_sq_weighted
  refine ⟨C,hC,?_⟩
  intro N a T u hT
  exact hbound T u hT (Finset.Icc 1 N) a (fun n hn => (Finset.mem_Icc.mp hn).1)

/-- Weighted arithmetic-energy comparison for the actual density increment. -/
def MollifiedWeightedDensityBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X N : ℕ, 1 ≤ X → X ≤ N →
    ∀ δ η U V : ℝ, 0 < δ → 0 < η → δ+2*η < 1 → δ+5*η < U → U ≤ V →
      2*(2+η⁻¹)^2 ≤ (X : ℝ)^η →
    let M := Density.Detector.mollifiedWeightedEnergyBound C X N
      (1-δ-2*η) (1+δ+6*η) (U-(δ+5*η)) (V+(δ+5*η))
    let K := (V-U+2*η)*((X : ℝ)^(-η)*(2+η⁻¹)^2)^2
    (Zeta.zeroDensityCount (1-δ) V : ℝ) ≤ (Zeta.zeroDensityCount (1-δ) U : ℝ) +
      (M + (4/3 : ℝ)*min M K)/(2*η*Real.log ((δ+4*η)/(δ+3*η)))

theorem layer4_mollified_weighted_density_comparator : MollifiedWeightedDensityBenchmark :=
  Zeta.zeroDensityCount_le_mollified_weighted_energy

/-- Exact smoothed decomposition of the genuine mollified ζ error. -/
def MollifiedSmoothedIdentityBenchmark : Prop :=
  ∀ X : ℕ, 1 ≤ X → ∀ s : ℂ, s ≠ 1 → 1/2 < s.re → s.re ≤ 1 →
    ∀ Y : ℝ, 1 ≤ Y →
    riemannZeta s*Density.Detector.finiteSeries (μ : ArithmeticFunction ℂ) X s-1 =
      2*(Density.Detector.Smooth.detectorTail X s Y -
        Density.Detector.Smooth.detectorCriticalIntegral X s Y -
        Density.Detector.Smooth.detectorPrincipalPole X s Y +
        (Density.Detector.Smooth.detectorWeight (1/Y)-1/2))

theorem layer4_mollified_smoothed_identity_comparator : MollifiedSmoothedIdentityBenchmark :=
  fun X hX _ hs hσ hσ₁ _ hY => Density.Detector.Smooth.mollifiedError_eq_smoothed_terms X hX hs hσ hσ₁ hY

/-- The smoothed tail's arithmetic energy stops at the smoothing cutoff. -/
def SmoothedTailLocalMomentBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ∀ Y : ℝ, 0 < Y → ∀ a T u : ℝ, 1 ≤ T →
    (∫ t in Icc (u-T) (u+T),
      ‖Density.Detector.Smooth.detectorTail X ((a : ℂ)+(t : ℂ)*Complex.I) Y‖^2) ≤
      C*∑ n ∈ Finset.Ioc X ⌊Y⌋₊, (T+(n : ℝ))*(n.divisors.card : ℝ)^2*(n : ℝ)^(-2*a)

theorem layer4_smoothed_tail_local_moment_comparator : SmoothedTailLocalMomentBenchmark :=
  Density.Detector.Smooth.integral_detectorTail_norm_sq_le_weighted

/-- The weighted critical product keeps the (X^2) off-diagonal logarithmic power. -/
def CriticalProductSecondMomentBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ T : ℝ, 2 ≤ T →
    let f := fun v : ℝ => Density.Moment.momentHeightWeight T v *
      ‖riemannZeta ((1/2 : ℂ)+(v : ℂ)*Complex.I) *
        Density.Detector.finiteSeries (μ : ArithmeticFunction ℂ) X ((1/2 : ℂ)+(v : ℂ)*Complex.I)‖^2
    let L := 1+Real.log (X*X : ℕ)
    Integrable f ∧ (∫ v : ℝ, f v) ≤ C*Real.sqrt (T*(Real.log T)^4 * (T*L^4+(X*X : ℕ)*L^3))

theorem layer4_critical_product_second_moment_comparator : CriticalProductSecondMomentBenchmark := by
  simpa only [CriticalProductSecondMomentBenchmark, Density.Detector.Smooth.criticalProduct, zero_add] using
    Density.Moment.weighted_criticalProduct_second_moment

/-- Critical-line convolution in the shifted detector, integrated over height. -/
def CriticalIntegralSecondMomentBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ T : ℝ, 2 ≤ T →
    ∀ α a Y : ℝ, 1/2 < α → α ≤ a → a ≤ 7/6 → 1 ≤ Y →
    let L := 1+Real.log (X*X : ℕ)
    let f := fun t : ℝ =>
      ‖Density.Detector.Smooth.detectorCriticalIntegral X ((a : ℂ)+(t : ℂ)*Complex.I) Y‖^2
    IntegrableOn f (Icc (-T) T) ∧
      (∫ t in Icc (-T) T, f t) ≤
        C*(Y^(1/2-α)/(α-1/2))^2*Real.sqrt (T*(Real.log T)^4*(T*L^4+(X*X : ℕ)*L^3))

theorem layer4_critical_integral_second_moment_comparator : CriticalIntegralSecondMomentBenchmark :=
  Density.Detector.Smooth.detectorCriticalIntegral_second_moment

/-- The genuine mollified error has the fourth-log moment on both sides of one. -/
def SmoothedMollifiedShellMomentBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 16 ≤ T → ∃ X : ℕ, 1 ≤ X ∧ T ≤ X ∧ (X : ℝ) ≤ 2*T ∧
    ∀ α a : ℝ, 3/4 ≤ α → α ≤ 1 → α ≤ a → a ≤ 7/6 → (1-α)^2*Real.log T ≤ 1 →
    (∫ t in Icc (T/2) T,
      ‖riemannZeta ((a : ℂ)+(t : ℂ)*Complex.I)*
        Density.Detector.finiteSeries (μ : ArithmeticFunction ℂ) X ((a : ℂ)+(t : ℂ)*Complex.I)-1‖^2) ≤
      C*T^(3*(1-α)/(2-α))*(Real.log T)^4

theorem layer4_smoothed_mollified_shell_moment_comparator : SmoothedMollifiedShellMomentBenchmark :=
  Density.Moment.smoothed_mollifiedError_shell_ingham_power

/-- A single mollifier gives a fourth-log moment all the way to the right of the strip. -/
def TwoThirdsMollifiedMomentBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 16 ≤ T →
    ∃ X : ℕ, 1 ≤ X ∧ T ≤ X ∧ (X : ℝ) ≤ 2*T ∧
    ∀ α a : ℝ, 3/4 ≤ α → α ≤ 1 → α ≤ a →
    (∫ t in Icc ((1/2 : ℝ)*T^(2/3 : ℝ)) T,
      ‖riemannZeta ((a : ℂ)+(t : ℂ)*Complex.I)*
        Density.Detector.finiteSeries (μ : ArithmeticFunction ℂ) X
          ((a : ℂ)+(t : ℂ)*Complex.I)-1‖^2) ≤ C*(T^(3*(1-α))*(Real.log T)^4)

theorem layer4_two_thirds_mollified_moment_comparator : TwoThirdsMollifiedMomentBenchmark :=
  Density.Moment.mollifiedError_two_thirds_window_log_four

/-- Actual analytic Halasz energy, with the square-root-height and harmonic-row terms. -/
def ActualHalaszBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (U V : ℕ), 1 ≤ U → U ≤ V → V ≤ 2*U →
    ∀ T : ℝ, 1 ≤ T → ∀ {ι : Type*} [Fintype ι] (t : ι → ℝ) (a : ℕ → ℂ),
    (∀ i, |t i| ≤ T) → (∀ i j, i ≠ j → 1 ≤ |t i-t j|) →
    (∑ i, ‖∑ n ∈ Finset.Ioc U V, a n*(n : ℂ)^(-(t i : ℂ)*Complex.I)‖^2) ≤
      ((U : ℝ)+C*((Fintype.card ι : ℝ)*Real.sqrt (2*T)+2*(U : ℝ)*(1+Real.log (2*T))))*
        Density.coefficientEnergy (Finset.Ioc U V) a

theorem layer4_actual_halasz_comparator : ActualHalaszBenchmark := by
  refine ⟨Density.Oscillation.logarithmicKernelConstant,
    Density.Oscillation.logarithmicKernelConstant_pos,?_⟩
  intro U V hU hUV hV T hT ι inst t a ht hs
  exact Density.Oscillation.halasz_block_energy t U V hU hUV hV a T hT ht hs

/-- The actual two-term analytic large-value count, with variable real parts. -/
def ActualHalaszLargeValuesBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (S : Finset ι) (t β : ι → ℝ)
    (U : ℕ), 1 ≤ U → ∀ (a : ℕ → ℂ) (T σ b W : ℝ), 1 ≤ T → 0 < W →
    σ ≤ b → b-σ ≤ 1 → (∀ i ∈ S, β i ∈ Icc σ b) →
    (∀ i ∈ S, |t i| ≤ T) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
    (∀ i ∈ S, W ≤ ‖∑ n ∈ Finset.Ioc U (2*U), a n*(n : ℂ)^(-((β i : ℂ)+(t i : ℂ)*Complex.I))‖) →
    (S.card : ℝ) ≤ C*(1+Real.log (2*U))^6*(1+Real.log (2*T))*
      ((U : ℝ)*Density.coefficientEnergy (Finset.Ioc U (2*U)) (Density.verticalCoefficients a σ)/W^2+
        (U : ℝ)*T*(Density.coefficientEnergy (Finset.Ioc U (2*U)) (Density.verticalCoefficients a σ))^3/W^6)

theorem layer4_actual_halasz_large_values_comparator : ActualHalaszLargeValuesBenchmark := by
  refine ⟨Density.Oscillation.halaszCountConstant,Density.Oscillation.halaszCountConstant_pos,?_⟩
  intro ι S t β U hU a T σ b W hT hW hσb hlen hβ ht hs hw
  exact Density.Oscillation.halasz_complex_large_values_two_term S t β U hU a T σ b W
    hT hW hσb hlen hβ ht hs hw

/-- Closed proof of the 1940 curved density exponent, with multiplicities and uniform sigma. -/
theorem layer4_ingham_comparator : Ingham1940Density := Zeta.ingham_density_epsilon

/-- Closed proof of global 12/5, retaining uniform sigma, all heights and multiplicities. -/
theorem layer4_huxley_global_comparator : HuxleyGlobalDensity :=
  Zeta.hasZeroDensityEstimate_twelve_fifths

/-- Closed restricted curved proof; its real-part range stops at 5/6. -/
theorem layer4_huxley_restricted_comparator : Huxley1972RestrictedDensity :=
  Zeta.huxley_curved_restricted_density_epsilon

/-- The full independent curved benchmark is closed, uniformly through sigma=1. -/
theorem layer4_huxley_comparator : Huxley1972Density :=
  Zeta.huxley_curved_density_epsilon

/-- The pointwise critical-line Weyl bound for the actual zeta function. -/
def ZetaWeylBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
    ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖ ≤ C*|t|^(1/6 : ℝ)*(1+Real.log |t|)

theorem layer4_zeta_weyl_comparator : ZetaWeylBenchmark :=
  Zeta.riemannZeta_critical_weyl_bound

/-- The Weyl growth exponents on both halves of the closed critical strip. -/
def ZetaWeylStripBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 2 ≤ |t| →
    ‖riemannZeta ((σ : ℂ)+(t : ℂ)*Complex.I)‖ ≤
      C*|t|^(max ((1-σ)/3) (1/2-2*σ/3))*(1+Real.log |t|)

theorem layer4_zeta_weyl_strip_comparator : ZetaWeylStripBenchmark :=
  Zeta.riemannZeta_weyl_full_strip

/-- The critical-line Weyl bound for all complex derivatives, with one absolute constant. -/
def ZetaWeylDerivativeBenchmark : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 ≤ |t| → ∀ k : ℕ,
    ‖iteratedDeriv k riemannZeta ((1/2 : ℂ)+(t : ℂ)*Complex.I)‖ ≤
      C*(k.factorial : ℝ)*|t|^(1/6 : ℝ)*(1+Real.log |t|)*(8*(1+Real.log |t|))^k

theorem layer4_zeta_weyl_derivative_comparator : ZetaWeylDerivativeBenchmark :=
  Zeta.riemannZeta_critical_iteratedDeriv_weyl

/-- Closed actual short-sum bound, with the square-root-length hypothesis explicit. -/
theorem layer4_weyl_short_sum_comparator : WeylShortSumBenchmark := by
  refine ⟨Density.Oscillation.logarithmicWeylConstant,
    Density.Oscillation.logarithmicWeylConstant_pos,?_⟩
  exact Density.Oscillation.logarithmic_block_weyl

theorem layer4_weighted_weyl_comparator : WeightedWeylBenchmark := by
  refine ⟨Density.Oscillation.logarithmicWeylConstant,
    Density.Oscillation.logarithmicWeylConstant_pos,?_⟩
  exact Density.Oscillation.logarithmic_block_weighted_weyl

theorem layer4_general_weyl_comparator : GeneralWeylBenchmark := by
  refine ⟨Density.Oscillation.logarithmicWeylConstant,
    Density.Oscillation.logarithmicWeylConstant_pos,?_⟩
  exact Density.Oscillation.logarithmic_block_general_weyl

/-- Both analytic inputs now control the actual detector, with one uniform coefficient. -/
theorem layer4_actual_mobius_pointwise_comparator : ActualMobiusPointwiseBenchmark := by
  have hW := Density.Oscillation.logarithmicWeylConstant_pos
  have hS := Density.Oscillation.logarithmicSecondConstant_pos
  let D := Density.Oscillation.logarithmicWeylConstant+Density.Oscillation.logarithmicSecondConstant+1
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨2*D,by positivity,?_⟩
  intro X U V hU hXU hUV hV β t Y hβ hβ1 ht hY
  let A := Real.sqrt (U : ℝ)*|t|^(1/6 : ℝ)+(U : ℝ)*((U : ℝ)/|t|)^(1/4 : ℝ)+
    (U : ℝ)/|t|^(1/3 : ℝ)
  let B := Real.sqrt |t|+(U : ℝ)/Real.sqrt |t|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  constructor
  · have hh := Density.Detector.Smooth.polynomial_block_general_weyl X U V hU hXU hUV hV β t Y hβ hβ1 ht hY
    have hb : Density.Oscillation.logarithmicWeylConstant*A+1 ≤ D*(1+A) := by dsimp [D]; nlinarith
    have hp := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(X : ℝ)*(U : ℝ)^(-β) by positivity)
    apply hh.trans
    convert hp using 1 <;> (try dsimp [A,D,Density.Oscillation.generalWeylCost]) <;> ring
  · have htp : 0 < |t| := by linarith
    have hh := Density.Detector.Smooth.polynomial_block_second_derivative X U V hU hXU hUV hV β t Y hβ hβ1
      (abs_pos.mp htp) hY
    have hb : Density.Oscillation.logarithmicSecondConstant*B+1 ≤ D*(1+B) := by dsimp [D]; nlinarith
    have hp := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(X : ℝ)*(U : ℝ)^(-β) by positivity)
    apply hh.trans
    convert hp using 1 <;> (try dsimp [B,D,Density.Oscillation.secondDerivativeCost]) <;> ring

/-- This is the actual polynomial branch; zero counting and multiplicities are separate. -/
theorem layer4_upper_typeI_comparator : UpperHuxleyTypeIBenchmark := by
  intro η δ ε hη hδ hδη hε
  exact Density.Moment.huxley_upper_actual_tail_epsilon_count η δ ε hη hδ hδη hε

theorem densityPower_iff (b : ℝ) :
    DensityPower (fun σ => b*(1-σ)) ↔ Zeta.HasZeroDensityEstimate b := Iff.rfl

/-- Uniformity in sigma is retained when combining two density exponents. -/
theorem densityPower_of_two {f g h : ℝ → ℝ} (hf : DensityPower f) (hg : DensityPower g)
    (hcover : ∀ σ : ℝ, σ ∈ Icc (1/2) 1 → f σ ≤ h σ ∨ g σ ≤ h σ) :
    DensityPower h := by
  intro ε hε
  obtain ⟨C,hC,hf⟩ := hf ε hε
  obtain ⟨D,hD,hg⟩ := hg ε hε
  refine ⟨max C D,lt_max_of_lt_left hC,fun σ hσ T hT => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  rcases hcover σ hσ with hs | hs
  · exact (hf σ hσ T hT).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
      (Real.rpow_nonneg (by linarith) _) (le_of_lt (lt_max_of_lt_left hC)))
  · exact (hg σ hσ T hT).trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
      (Real.rpow_nonneg (by linarith) _) (le_of_lt (lt_max_of_lt_left hC)))

/-- Ingham below 3/4 and Huxley above 3/4 give the classical global 12/5 exponent. -/
theorem huxley_global_comparator (hi : Ingham1940Density) (hh : Huxley1972Density) :
    Zeta.HasZeroDensityEstimate (12/5) := by
  apply (densityPower_iff _).1
  apply densityPower_of_two hi hh
  intro σ hσ
  have hnonneg : 0 ≤ 1-σ := by linarith [hσ.2]
  by_cases hs : σ ≤ 3/4
  · left
    have hd : 0 < 2-σ := by linarith
    have hb : (3 : ℝ)/(2-σ) ≤ 12/5 := (div_le_iff₀ hd).2 (by linarith)
    calc
      _ = (3/(2-σ))*(1-σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hnonneg
  · right
    have hd : 0 < 3*σ-1 := by linarith
    have hb : (3 : ℝ)/(3*σ-1) ≤ 12/5 := (div_le_iff₀ hd).2 (by linarith)
    calc
      _ = (3/(3*σ-1))*(1-σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hnonneg

/-- Ingham and full Huxley close the two outer real-part intervals. -/
theorem layer4_guth_maynard_outer_comparator : GuthMaynard2024OuterDensity :=
  Zeta.guth_maynard_outer_density_epsilon

/-- The sampling benchmark contains the literal polynomial, coefficient energy and traces. -/
theorem layer4_guth_sampling_trace_comparator : GuthMaynardSamplingTraceBenchmark := by
  intro cutoff N W hW b V hV hLarge
  have hh := Density.GuthMaynard.gm_largeValues_energy_dispersion cutoff N W hW b V hV
    (by simpa only [Density.GuthMaynard.gmSmoothDirichletPoly,
      Density.GuthMaynard.dyadicInterval] using hLarge)
  rw [Density.GuthMaynard.gmCubicSpectralDispersion_eq_trace] at hh
  have he : (∑ n : Density.GuthMaynard.GMColumn N, ‖b n‖^2) =
      ∑ n ∈ Finset.Ioc N (2*N), ‖b n‖^2 := by
    change (∑ n : {n : ℕ // n ∈ Finset.Ioc N (2*N)}, ‖b n‖^2) = _
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.Ioc N (2*N)) (fun n => ‖b n‖^2)
  rw [he] at hh
  exact hh

/-- The first-trace comparison keeps the literal real integral and all quantifiers. -/
theorem layer4_guth_first_trace_comparator : GuthMaynardFirstTraceBenchmark := by
  intro cutoff A J hJ
  simpa only [Density.GuthMaynard.gmCutoffL2Sq] using
    Density.GuthMaynard.gmMatrix_hilbertSchmidt_trace_estimate cutoff A J hJ

/-- A constant selected before t and ξ controls every ordinate and Fourier mode. -/
theorem layer4_guth_uniform_fourier_comparator : GuthMaynardUniformFourierBenchmark :=
  Density.GuthMaynard.gmTraceFourier_uniform_decay

/-- The cubic comparison uses literal distance/interval hypotheses and the actual trace. -/
theorem layer4_guth_cubic_remainder_comparator : GuthMaynardCubicRemainderBenchmark := by
  intro cutoff ε hε
  obtain ⟨K,hK,h⟩ := Density.GuthMaynard.gmMatrix_cubic_trace_two_piece_remainder cutoff ε hε
  refine ⟨K,hK,?_⟩
  intro N W T hN hT hNT hTN hs hi
  simpa only [Density.GuthMaynard.gmCubicDiagonalMain,Density.GuthMaynard.gmCutoffL2Sq] using
    h N W hN hT hNT hTN hs hi

/-- The complete reflection comparator expands the smoothing/length/polynomial definitions. -/
theorem layer4_guth_complete_reflection_comparator : GuthMaynardCompleteReflectionBenchmark := by
  intro cutoff A ε hA hε
  obtain ⟨C,T_min,hC,hT_min,h⟩ :=
    Density.GuthMaynard.gmScaledQuantitativeSmoothReflection_native cutoff A ε hA hε
  refine ⟨C,T_min,hC,hT_min,?_⟩
  intro T T₀ t N hT hN hNT hT₀ hlo hhi ht
  simpa only [Density.GuthMaynard.gmReflectionHeight,Density.GuthMaynard.gmReflectionEta,
    Density.GuthMaynard.gmReflectionLength,Density.GuthMaynard.gmReflectionDirichletPoly] using
    h hT hN hNT hT₀ hlo hhi ht

/-- The remaining second moment is the literal ordered sum over the original finite set. -/
theorem layer4_guth_cubic_moment_comparator : GuthMaynardCubicMomentBenchmark := by
  intro cutoff ε hε
  obtain ⟨K,hK,h⟩ := Density.GuthMaynard.gmMatrix_cubic_trace_moment_remainder cutoff ε hε
  refine ⟨K,hK,?_⟩
  intro N W T hN hT hNT hTN hs hi
  simpa only [Density.GuthMaynard.gmCubicDiagonalMain,Density.GuthMaynard.gmCutoffL2Sq,
    Density.GuthMaynard.gmTraceNonzeroDifferenceMoment_eq_source] using
    h N W hN hT hNT hTN hs hi

/-- The Heath--Brown comparison expands both the source polynomial and its index set. -/
theorem layer4_heath_brown_difference_comparator : HeathBrownDifferenceMeanSquareBenchmark := by
  intro ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := Density.GuthMaynard.heathBrownDifferenceSetMeanSquare_native ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W a hN hT hs hi ha
  simpa only [Density.GuthMaynard.sourceDirichletPoly,Density.GuthMaynard.dyadicInterval] using
    h N T W a hN hT hs hi ha

/-- Closed trace-moment comparison with the finite-set sum unfolded. -/
theorem layer4_guth_poisson_tail_moment_comparator : GuthMaynardPoissonTailMomentBenchmark := by
  intro cutoff k hk ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := Density.GuthMaynard.gmTraceNonzeroDifferenceMoment_estimate cutoff hk ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W hN hT hNT hW hs hi
  simpa only [Density.GuthMaynard.gmTraceNonzeroDifferenceMoment_eq_source,
    Density.GuthMaynard.gmS2TracePaperShape] using h W hN hT hNT hW hs hi

/-- All three literal Proposition 6.1 powers are checked independently. -/
theorem layer4_guth_s2_comparator : GuthMaynardS2Benchmark := by
  intro cutoff k hk ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := Density.GuthMaynard.gmCubicS2_estimate cutoff hk ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W hN hT hNT hs hi
  simpa only [Density.GuthMaynard.gmS2PaperShape_eq] using h W hN hT hNT hs hi

/-- The energy convention and admissible length window are literal in the comparison. -/
theorem layer4_guth_s3_energy_comparator : GuthMaynardS3EnergyBenchmark := by
  intro cutoff ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := Density.GuthMaynard.gmCubicS3_prop8_1_native cutoff ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W hT hN hNT hlo hs hi
  simpa only [Density.GuthMaynard.ApproxAddEnergy,Density.GuthMaynard.approximateAdditiveQuadruples] using
    h hT hN hNT hlo hs hi

/-- The tolerance bridge recovers the paper's literal strict-energy convention. -/
theorem layer4_guth_s3_strict_energy_comparator : GuthMaynardStrictS3EnergyBenchmark := by
  intro cutoff ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := Density.GuthMaynard.gmCubicS3_prop8_1_strict_energy cutoff ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W hT hN hNT hlo hs hi
  simpa only [Density.GuthMaynard.strictAddEnergy] using h hT hN hNT hlo hs hi

open Density.GuthMaynard in
/-- The literal selected-scale integral follows from the proved finite supremum. -/
theorem layer4_guth_affine_comparator : GuthMaynardAffineBenchmark := by
  intro f hf hs ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmAffine_proposition9_1_native f hf hs ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro T M A B D hT hM hMT hA hAM hB hBM hD hDM
  have hj := gmAffineTransformIntegral_le_J (f : ℝ → ℝ) hM
    (mem_gmAffineScaleTriples.mpr ⟨hA,hAM,hB,hBM,hD,hDM⟩)
  have hb := hj.trans (h hT hM hMT)
  simpa only [gmAffineTransformIntegral,gmAffineTransformSum,gmAffineTerm,
    gmAffineSignedShell,gmAffinePositiveShell,gmAffineCentralShell,
    Nat.cast_mul,Nat.cast_ofNat] using hb

open Density.GuthMaynard in
/-- The coefficient family is fixed before the varying physical height. -/
theorem layer4_guth_affine_height_comparator : GuthMaynardAffineHeightFamilyBenchmark := by
  intro D hD ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmAffine_proposition9_1_height_family_native D hD hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro T hT f hf hs hp M hM hMT
  apply h hT f hf hs _ hM hMT
  intro δ hδ n
  simpa only [GMAffineHeightFourierMassBound, pow_zero, one_mul] using hp δ hδ n

open Density.GuthMaynard in
/-- The actual S3 physical-scale form retains the full negligible error. -/
theorem layer4_guth_refined_s3_comparator : GuthMaynardRefinedS3Benchmark := by
  intro cutoff ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmCubicS3_prop10_1_native cutoff ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T W hT hN hNT hlo hs hi
  simpa only [ApproxAddEnergy,approximateAdditiveQuadruples] using h hT hN hNT hlo hs hi

open Density.GuthMaynard in
/-- A literal sample/quadruple statement checks all Proposition 11.1 powers. -/
theorem layer4_guth_large_values_energy_comparator : GuthMaynardLargeValuesEnergyBenchmark := by
  intro ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmEnergy_prop11_1_native ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T σ W b hN hT hNT hlo hs hi hb hv
  simpa only [ApproxAddEnergy,approximateAdditiveQuadruples,sourceDirichletPoly,dyadicInterval] using
    h N T σ W b hN hT hNT hlo hs hi hb hv

open Density.GuthMaynard in
/-- All four terms and source hypotheses remain visible after energy substitution. -/
theorem layer4_guth_energy_s3_comparator : GuthMaynardEnergyS3Benchmark := by
  intro cutoff ε hε
  obtain ⟨C,T₀,hC,hT₀,h⟩ := gmCubicS3_prop11_2_native cutoff ε hε
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro N T σ W b hN hT hNT hlo hs hi hb hv
  simpa only [sourceDirichletPoly,dyadicInterval] using h N T σ W b hN hT hNT hlo hs hi hb hv

open Density.GuthMaynard in
/-- The literal closed-sum comparator uses the native endpoint bridge. -/
theorem layer4_guth_published_large_values_comparator : GuthMaynardPublishedLargeValuesBenchmark := by
  simpa only [PublishedGuthMaynardLargeValues, GuthMaynardPublishedLargeValuesBenchmark,
    publishedSourceDirichletPoly, publishedDyadicInterval, IsSeparated, InBaseInterval] using
    guthMaynardLargeValues_published_native

/-- Guth–Maynard Theorem 1.2, with the same uniform epsilon and multiplicities. -/
theorem layer4_guth_density_comparator : GuthMaynard2024Density :=
  Zeta.guth_maynard_density_epsilon

/-- The proved central estimate includes the two transition endpoints. -/
theorem layer4_guth_central_comparator : GuthMaynard2024CentralDensity := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := Zeta.guth_maynard_central_density_epsilon ε hε
  exact ⟨C,hC,fun σ hσ T hT => h σ ⟨hσ.1.le,hσ.2.le⟩ T hT⟩

/-- The outer-range proof gives the equivalence with the central estimate. -/
theorem guthMaynard_density_iff_central :
    GuthMaynard2024Density ↔ GuthMaynard2024CentralDensity := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,hb⟩ := h ε hε
    refine ⟨C,hC,?_⟩
    intro σ hσ T hT
    exact hb σ ⟨by linarith [hσ.1],by linarith [hσ.2]⟩ T hT
  · intro h ε hε
    obtain ⟨C,hC,hout⟩ := layer4_guth_maynard_outer_comparator ε hε
    obtain ⟨D,hD,hmid⟩ := h ε hε
    refine ⟨C+D,by positivity,?_⟩
    intro σ hσ T hT
    by_cases ho : σ ≤ 7/10 ∨ 4/5 ≤ σ
    · have hc := hout σ hσ ho T hT
      exact hc.trans (mul_le_mul_of_nonneg_right (show C ≤ C+D by linarith) (by positivity))
    · have hm := not_or.mp ho
      have hc := hmid σ ⟨lt_of_not_ge hm.1,lt_of_not_ge hm.2⟩ T hT
      exact hc.trans (mul_le_mul_of_nonneg_right (show D ≤ C+D by linarith) (by positivity))

/-- The newer curved bound combines with Ingham to give 30/13, not 12/5. -/
theorem guthMaynard_global_comparator (hi : Ingham1940Density)
    (hg : GuthMaynard2024Density) : Zeta.HasZeroDensityEstimate (30/13) := by
  apply (densityPower_iff _).1
  apply densityPower_of_two hi hg
  exact Zeta.ingham_or_guth_exponent_le

/-- Ingham and the proved Guth–Maynard curve give the global 30/13 estimate. -/
theorem layer4_guth_global_30_13_comparator : Zeta.HasZeroDensityEstimate (30/13) :=
  guthMaynard_global_comparator layer4_ingham_comparator layer4_guth_density_comparator

/-- Cramer's conjectural logarithmic gap has every positive power as an upper bound. -/
theorem cramer_positive_exponent {δ : ℝ} (hδ : 0 < δ) (h : CramerGapBound) :
    ShortIntervalExponent δ := by
  obtain ⟨C,hC,hgap⟩ := h
  have hlog : ∀ᶠ x : ℝ in atTop, (Real.log x)^2 ≤ x^δ := by
    have hb := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hδ).eventuallyLE
    filter_upwards [hb,eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hh : |(Real.log x)^2| ≤ x^δ := by
      simpa only [Real.norm_eq_abs,Real.rpow_two,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ)] using! hx
    exact (le_abs_self _).trans hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hgap,tendsto_natCast_atTop_atTop.eventually hlog] with p hp hplog hprime
  obtain ⟨q,hq,hlo,hhi⟩ := hp hprime
  exact ⟨q,hq,hlo,hhi.trans (mul_le_mul_of_nonneg_left hplog hC.le)⟩

/-- The missing Layer 0 conditional bridge is supplied without assuming Cramer's conjecture. -/
theorem cramer_implies_eventual_legendre (h : CramerGapBound) :
    ∀ᶠ n : ℕ in atTop, LegendreAt n :=
  legendre_eventually_of_shortIntervalExponent_lt_half (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num) (cramer_positive_exponent (by norm_num) h)

/-- The logarithm costs an arbitrary positive epsilon, not an unconditional RH proof. -/
theorem rhGap_exponent_comparator (h : RHGapBound) : ForwardProgress (1/2) := by
  apply (forwardProgress_iff _).2
  apply statement_of_shortIntervalExponentLimit (by norm_num)
  intro ε hε
  obtain ⟨C,hC,hgap⟩ := h
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x^ε := by
    filter_upwards [(isLittleO_log_rpow_atTop hε).eventuallyLE,
      eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hh : |Real.log x| ≤ x^ε := by
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx0 ε)] using hx
    exact (le_abs_self _).trans hh
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hgap,
    tendsto_natCast_atTop_atTop.eventually hlog,eventually_ge_atTop (1 : ℕ)]
      with p hp hplog hp1 hprime
  obtain ⟨q,hq,hlo,hhi⟩ := hp
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hqp : p < q := by exact_mod_cast hlo
  refine ⟨q,hq,hqp,?_⟩
  have hh : (q : ℝ)-p ≤ C*(p : ℝ)^(1/2 : ℝ)*Real.log p := by
    rw [Real.sqrt_eq_rpow] at hhi
    linarith
  calc
    _ ≤ C*(p : ℝ)^(1/2 : ℝ)*Real.log p := hh
    _ ≤ C*(p : ℝ)^(1/2 : ℝ)*(p : ℝ)^ε :=
      mul_le_mul_of_nonneg_left hplog (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hppos]

/-- The finite prime criterion retains the two endpoint errors and the half-weight loss. -/
def IntervalPrimeCriterion : Prop :=
  ∃ C > 0, ∀ H : ℝ, 7 ≤ H → ∃ T ∈ Ioo H (H+1), ∀ σ : ℝ, 1 < σ →
    ∀ x h : ℝ, 1 ≤ x → 0 ≤ h →
      Zeta.intervalZeroMass x T * h + Zeta.intervalPerronError C H T σ x +
        Zeta.intervalPerronError C H T σ (x+h) + Real.log x / 2 +
        2 * Real.sqrt (x+h) * Real.log (x+h) < h → HasPrimeIn x h

/-- The density transfer is uniform in the zero-free width at each height. -/
def IntervalZeroMassBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 7 ≤ T → ∀ x : ℝ, T^(12/5 : ℝ) ≤ x →
    ∀ η : ℝ, (∀ s ∈ Zeta.symmetricZeros T, s.re ≤ 1-η) →
      Zeta.intervalZeroMass x T ≤ C * (1+Real.log T)^39 * (T^(12/5 : ℝ)/x)^η

/-- Prime existence at the Guth–Maynard exponent, with coefficient one. -/
theorem layer5_power_comparator : ForwardProgress (17/30) :=
  (forwardProgress_iff _).mpr Zeta.guthMaynard_prime_intervals

end Legendre.Literature
