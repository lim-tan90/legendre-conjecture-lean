/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.FourthMomentFixedCutoffs
public import Legendre.Layer4.FourthMoment.DivisorDiagonalRemainder
public import Legendre.Layer4.FourthMoment.XiShortPolynomial
public import Legendre.Layer4.FourthMoment.XiCriticalCoefficientEstimates
public import Legendre.Layer4.FourthMoment.XiFourthMomentShell

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

private theorem sqrt_scaled_cubic_mul_sqrt_scaled_fourth {A B T L : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ T) (hl : 0 ≤ L) :
    √(A*T*L^3)*√(B*T*L^4) = √A*√B*T*L^(7/2 : ℝ) := by
  have h3 : √(L^3) = L^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast L 3,← Real.rpow_mul hl]
    norm_num
  have h4 : √(L^4) = L^(2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast L 4,← Real.rpow_mul hl]
    norm_num
  rw [Real.sqrt_mul (mul_nonneg ha ht),Real.sqrt_mul ha,
    Real.sqrt_mul (mul_nonneg hb ht),Real.sqrt_mul hb,h3,h4]
  calc
    _ = (√A*√B)*(√T*√T)*(L^(3/2 : ℝ)*L^(2 : ℝ)) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt ht,← Real.rpow_add' hl (by norm_num : (3/2 : ℝ)+2 ≠ 0)]
      norm_num

/-- Simultaneous cubic-log bounds for the unreflected approximation error
and the polynomial main term at any pair of comparable cutoffs. -/
theorem xiSquare_comparable_cutoff_bounds (D : ℝ) (hD : 0 < D) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      1 ≤ Real.log N → 10*T ≤ N → (N : ℝ) ≤ 16*T →
      |Real.log M-Real.log T| ≤ D → |Real.log N-Real.log T| ≤ D →
      IntegrableOn (fun t : ℝ => ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-
        xiCriticalPolynomial M t‖^2) (Icc (T/2) T) ∧
      (∫ t in Icc (T/2) T, ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-
        xiCriticalPolynomial M t‖^2) ≤ A*T*(1+Real.log T)^3 ∧
      |(∫ t : ℝ in T/2..T, ‖xiCriticalPolynomial M t‖^2)-
        (4*Real.pi^2)⁻¹*T*(Real.log T)^4/2| ≤ B*T*(1+Real.log T)^3 := by
  obtain ⟨C₀,hC₀,hE⟩ := exists_xiCriticalEnergy_height_remainder D hD.le
  obtain ⟨C₁,hC₁,hMean⟩ := xiSmoothedZetaSquare_short_quarter_mean
  let q : ℝ := (4*Real.pi^2)⁻¹
  refine ⟨C₁*(2+2*C₀+(1+D)^3),2*Real.pi+8+C₀/2,by positivity,by positivity,?_⟩
  intro M N T hT₁ hM hMT hNlog hNlo hNhi hMclose hNclose
  let L := 1+Real.log T
  let S := Icc (T/2) T
  let P := xiCriticalPolynomial M
  let O := q*T*(Real.log T)^4
  have hTp : 0 < T := zero_lt_one.trans_le hT₁
  have hlog := Real.log_nonneg hT₁
  have hTN : T ≤ (N : ℝ) := by linarith only [hNlo,hTp]
  have hMN : M ≤ N := by exact_mod_cast hMT.trans hTN
  have hN : 1 ≤ N := hM.trans hMN
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM₀ : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hLM : 1+Real.log M ≤ L :=
    add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hM₁) hMT) 1
  have hpowM (k : ℕ) : (1+Real.log M)^k ≤ L^k :=
    pow_le_pow_left₀ (by linarith only [Real.log_nonneg hM₁]) hLM _
  have hpowN : (1+Real.log N)^3 ≤ (1+D)^3*L^3 := by
    rw [← mul_pow]
    have hh := (abs_le.mp hNclose).2
    apply pow_le_pow_left₀ (by linarith only [hNlog])
    dsimp only [L]
    nlinarith only [hh,mul_nonneg hD.le hlog]
  have hEM := hE M T hM hT₁ hMclose
  have hEN := hE N T hN hT₁ hNclose
  have hMid : xiCriticalEnergy (Finset.Ioc M N) ≤ 2*C₀*L^3 := by
    rw [xiCriticalEnergy_Ioc hM hMN]
    have hi := (abs_le.mp hEN).2
    have hlo := (abs_le.mp hEM).1
    change |Real.log M-Real.log T| ≤ D at hMclose
    change xiCriticalEnergy (Finset.Icc 1 N)-(Real.log T)^4/(4*Real.pi^2) ≤ C₀*L^3 at hi
    change -(C₀*L^3) ≤ xiCriticalEnergy (Finset.Icc 1 M)-(Real.log T)^4/(4*Real.pi^2) at hlo
    linarith only [hi,hlo]
  have hHead : T^(-(1/2 : ℝ))*coefficientEnergy (Finset.Icc 1 M)
      (verticalCoefficients zetaSquareCoefficient (1/4)) ≤ 2*L^3 := by
    apply (mul_le_mul_of_nonneg_left (xiQuarterEnergy_le M hM) (by positivity)).trans
    have hh : T^(-(1/2 : ℝ))*√(M : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hTp.le,← Real.sqrt_eq_rpow,← div_eq_inv_mul,div_le_one (Real.sqrt_pos.2 hTp)]
      exact Real.sqrt_le_sqrt hMT
    have hp := mul_le_mul hh (hpowM 3) (pow_nonneg (by linarith only [Real.log_nonneg hM₁]) _) zero_le_one
    linear_combination 2*hp
  obtain ⟨hXint,hX⟩ := hMean M N T hT₁ hM hMT hNlog hNlo hNhi
  have hXbound : (∫ t in S, ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-P t‖^2) ≤
      C₁*T*(2+2*C₀+(1+D)^3)*L^3 := by
    apply hX.trans
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hHead hMid) hpowN)
      (mul_nonneg hC₁.le hTp.le)
    exact hh.trans_eq (by ring)
  have hPmean :
      |(∫ t : ℝ in T/2..T, ‖P t‖^2)-O/2| ≤
        (2*Real.pi+8+C₀/2)*T*L^3 := by
    let J := ∫ t : ℝ in T/2..T, ‖P t‖^2
    let V := xiCriticalEnergy (Finset.Icc 1 M)
    let Z := (Real.log T)^4/(4*Real.pi^2)
    have hP := abs_xiCriticalPolynomial_mean_sub_energy_le M hM (T/2) T
    rw [show T-T/2 = T/2 by ring] at hP
    have he : J-O/2 = (J-(T/2)*V)+(T/2)*(V-Z) := by
      dsimp only [O,q,Z]
      ring
    change |J-O/2| ≤ _
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ T/2)]
    have hm : (M : ℝ)*(1+Real.log M)^3 ≤ T*L^3 :=
      mul_le_mul hMT (hpowM 3) (pow_nonneg (by linarith only [Real.log_nonneg hM₁]) _) hTp.le
    have hb : |J-(T/2)*V| ≤ (2*Real.pi+8)*T*L^3 :=
      calc
        _ ≤ (2*Real.pi+8)*((M : ℝ)*(1+Real.log M)^3) := hP.trans_eq (by ring)
        _ ≤ (2*Real.pi+8)*(T*L^3) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    apply (add_le_add hb (mul_le_mul_of_nonneg_left hEM (by positivity : 0 ≤ T/2))).trans_eq
    ring
  exact ⟨hXint,hXbound.trans_eq (by ring),hPmean⟩

/-- The critical-line fourth moment on a high dyadic shell has an error
of logarithmic exponent seven halves. -/
theorem zeta_fourth_moment_shell_ingham_remainder :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ in T/2..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        (T*(Real.log T)^4)/(4*Real.pi^2)| ≤ C*T*(1+Real.log T)^(7/2 : ℝ) := by
  obtain ⟨a,D,T₀,ha,hD,hT₀,hCutoffs⟩ := exists_fourthMoment_fixed_cutoffs
  obtain ⟨A₀,B₀,hA₀,hB₀,hBounds⟩ := xiSquare_comparable_cutoff_bounds D hD
  let q : ℝ := (4*Real.pi^2)⁻¹
  let A : ℝ := 4*A₀
  let B : ℝ := 2*B₀+16
  have hq : 0 < q := by dsimp only [q]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  let C := 2*√A*√(B+q)+A+B
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro T hT
  let M := ⌊a*T⌋₊
  let N := fourthMomentContourCutoff T
  let L := 1+Real.log T
  let S := Icc (T/2) T
  let z := fun t : ℝ => riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)
  let P := xiCriticalPolynomial M
  let R := xiReflectedPolynomial M
  let E := ∫ t in S, ‖z t^2-R t‖^2
  let G := ∫ t in S, ‖R t‖^2
  let O := q*T*(Real.log T)^4
  have hT₂ := hT₀.trans hT
  have hT₁ : 1 ≤ T := by linarith only [hT₂]
  have hTp : 0 < T := zero_lt_one.trans_le hT₁
  have hTle : T/2 ≤ T := by linarith only [hTp]
  have hlog := Real.log_nonneg hT₁
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [hlog]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  obtain ⟨hM,hMT,hNlog,hNlo,hNhi,hMclose,hNclose,hgap⟩ := hCutoffs T hT
  obtain ⟨hXint,hXbound,hPmean⟩ := hBounds M N T hT₁ hM hMT hNlog hNlo hNhi hMclose hNclose
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hLM : 1+Real.log M ≤ L :=
    add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hM₁) hMT) 1
  have hpowM (k : ℕ) : (1+Real.log M)^k ≤ L^k :=
    pow_le_pow_left₀ (by linarith only [Real.log_nonneg hM₁]) hLM _
  have hz : Continuous z := zeta_critical_continuous
  have hr : Continuous R := continuous_xiReflectedPolynomial M
  have hEbound : E ≤ A*T*L^3 := by
    have he : IntegrableOn (fun t => ‖z t^2-R t‖^2) S :=
      ((hz.pow 2).sub hr |>.norm.pow 2).continuousOn.integrableOn_Icc
    have hb := integral_mono he (hXint.const_mul 4) (norm_riemannZeta_critical_sq_sub_reflected_le M)
    rw [integral_const_mul] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hXbound (by norm_num)).trans_eq (by dsimp only [A]; ring))
  have hCross :
      |(∫ t : ℝ in T/2..T, xiCriticalPhase t*(P t)^2).re| ≤ 8*T*L^3 := by
    apply (Complex.abs_re_le_norm _).trans
    have hL2 : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
    have hh := mul_le_mul hMT ((hpowM 2).trans hL2) (sq_nonneg _) hTp.le
    calc
      _ ≤ (8 : ℝ)*((M : ℝ)*(1+Real.log M)^2) :=
        (norm_integral_xiCriticalPhase_mul_polynomial_sq_log_two M T hTp hgap).trans_eq (by ring)
      _ ≤ 8*(T*L^3) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  have hGbound : |G-O| ≤ B*T*L^3 := by
    let F := ∫ t : ℝ in T/2..T, ‖P t‖^2
    let J := (∫ t : ℝ in T/2..T, xiCriticalPhase t*(P t)^2).re
    have hG : G = 2*F+2*J := xiReflectedPolynomial_mean_split M hTle
    rw [hG,show 2*F+2*J-O = 2*(F-O/2)+2*J by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := add_le_add (mul_le_mul_of_nonneg_left hPmean (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hCross (by norm_num : (0 : ℝ) ≤ 2))
    exact hh.trans_eq (by dsimp only [B]; ring)
  have hGupper : G ≤ (B+q)*T*L^4 := by
    have hL4 : L^3 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
    have hl : (Real.log T)^4 ≤ L^4 := pow_le_pow_left₀ hlog (by dsimp only [L]; linarith) _
    have hO : O ≤ q*T*L^4 := mul_le_mul_of_nonneg_left hl (mul_nonneg hq.le hTp.le)
    have hE4 := mul_le_mul_of_nonneg_left hL4 (mul_nonneg hB.le hTp.le)
    have hG := (abs_le.mp hGbound).2
    calc
      _ ≤ O+B*T*L^3 := by linarith only [hG]
      _ ≤ _ := (add_le_add hO hE4).trans_eq (by ring)
  have hLP : L^3 ≤ L^(7/2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  let Z := ∫ t in S, ‖z t^2‖^2
  have hΔ : |Z-G| ≤ 2*√E*√G+E := by
    have h := abs_div_integral_norm_sq_sub_le_of_mean (A := T/2) (B := T)
      (K := 1) zero_lt_one (f := fun t => z t^2) (hz.pow 2) hr
    simpa only [one_div,div_one] using h
  have hRoot : √E*√G ≤ √(A*T*L^3)*√((B+q)*T*L^4) :=
    mul_le_mul (Real.sqrt_le_sqrt hEbound) (Real.sqrt_le_sqrt hGupper)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sqrt_scaled_cubic_mul_sqrt_scaled_fourth hA.le (by positivity : 0 ≤ B+q) hTp.le hL₀] at hRoot
  have hΔ' : |Z-G| ≤ (2*√A*√(B+q)+A)*T*L^(7/2 : ℝ) := by
    have hEl := hEbound.trans (mul_le_mul_of_nonneg_left hLP (mul_nonneg hA.le hTp.le))
    have hh := add_le_add (mul_le_mul_of_nonneg_left hRoot (by norm_num : (0 : ℝ) ≤ 2)) hEl
    calc
      _ ≤ 2*(√E*√G)+E := by simpa only [mul_assoc] using hΔ
      _ ≤ 2*(√A*√(B+q)*T*L^(7/2 : ℝ))+A*T*L^(7/2 : ℝ) := hh
      _ = _ := by ring
  have hFinal : |Z-O| ≤ C*T*L^(7/2 : ℝ) := by
    rw [show Z-O = (Z-G)+(G-O) by ring]
    apply (abs_add_le _ _).trans
    have hb := hGbound.trans (mul_le_mul_of_nonneg_left hLP (mul_nonneg hB.le hTp.le))
    exact (add_le_add hΔ' hb).trans_eq (by dsimp only [C]; ring)
  rw [intervalIntegral.integral_of_le hTle,← integral_Icc_eq_integral_Ioc]
  change |(∫ t in S, ‖z t‖^4)-(T*(Real.log T)^4)/(4*Real.pi^2)| ≤ _
  rw [show (T*(Real.log T)^4)/(4*Real.pi^2) = O by dsimp only [O,q]; ring]
  simpa only [Z,norm_pow,← pow_mul,show (2 : ℕ)*2 = 4 by decide] using hFinal

end Legendre.Zeta
