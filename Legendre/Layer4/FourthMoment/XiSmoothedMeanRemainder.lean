/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiRightMixedCorrelation
public import Legendre.Layer4.FourthMoment.FourthMomentFixedCutoffs
public import Legendre.Layer4.FourthMoment.DivisorDiagonalRemainder
public import Legendre.Layer4.FourthMoment.XiShortPolynomial
public import Legendre.Layer4.FourthMoment.XiCriticalCoefficientEstimates
public import Legendre.Layer4.FourthMoment.XiFourthMomentShell

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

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

/-- The unreflected smoothed square contributes half the fourth-moment
main term, with a cubic-log error on each sufficiently high shell. -/
theorem xiSmoothedZetaSquare_shell_remainder :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ in T/2..T, ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)‖^2)-
        T*(Real.log T)^4/(8*Real.pi^2)| ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨a,D,T₀,_,hD,hT₀,hCutoffs⟩ := exists_fourthMoment_fixed_cutoffs
  obtain ⟨A,B,hA,hB,hBounds⟩ := xiSquare_comparable_cutoff_bounds D hD
  obtain ⟨K,hK,hCross⟩ := norm_integral_xiSmoothed_sub_mul_conj_critical_le
  refine ⟨A+2*K+B,T₀,by positivity,hT₀,?_⟩
  intro T hT
  let M := ⌊a*T⌋₊
  let N := fourthMomentContourCutoff T
  let I₀ := Icc (T/2) T
  let P := xiCriticalPolynomial M
  let H := fun t : ℝ => xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)
  let R := fun t : ℝ => H t-P t
  let X := fun t : ℝ => R t*star (P t)
  let L := 1+Real.log T
  let O := T*(Real.log T)^4/(8*Real.pi^2)
  have hT₁ : 1 ≤ T := by linarith only [hT₀,hT]
  have hAB : T/2 ≤ T := by linarith only [hT₁]
  obtain ⟨hM,hMT,hNlog,hNlo,hNhi,hMclose,hNclose,_⟩ := hCutoffs T hT
  obtain ⟨hrI,hR,hP⟩ := hBounds M N T hT₁ hM hMT hNlog hNlo hNhi hMclose hNclose
  have hsub : I₀ ⊆ Icc (-T) T := fun t ht => ⟨by linarith only [ht.1,hT₁],ht.2⟩
  have hp : Continuous P := subsetPolynomial_continuous _ _
  have hh : ContinuousOn H I₀ := (xiSmoothedZetaSquare_continuousOn T hT₁).mono hsub
  have hr : ContinuousOn R I₀ := hh.sub hp.continuousOn
  have hx : ContinuousOn X I₀ := hr.mul hp.star.continuousOn
  have hpI : IntegrableOn (fun t => ‖P t‖^2) I₀ := (hp.norm.pow 2).continuousOn.integrableOn_Icc
  have hxI : IntegrableOn X I₀ := hx.integrableOn_Icc
  have hxre : IntegrableOn (fun t => (X t).re) I₀ :=
    (continuous_re.comp_continuousOn hx).integrableOn_Icc
  have hExpand (t : ℝ) : ‖H t‖^2 = ‖P t‖^2+‖R t‖^2+2*(X t).re := by
    have he : H t = P t+R t := by dsimp only [R]; ring
    rw [he,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
      Complex.normSq_apply,Complex.normSq_apply]
    simp only [X,star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,add_re,add_im]
    ring
  have hEq :
      (∫ t in I₀, ‖H t‖^2)-(∫ t in I₀, ‖P t‖^2) =
        (∫ t in I₀, ‖R t‖^2)+2*(∫ t in I₀, X t).re := by
    simp_rw [hExpand]
    have hpr : IntegrableOn (fun t => ‖P t‖^2+‖R t‖^2) I₀ := hpI.add hrI
    have h2 : IntegrableOn (fun t => 2*(X t).re) I₀ := hxre.const_mul 2
    have hre : (∫ t in I₀, (X t).re) = (∫ t in I₀, X t).re := integral_re hxI
    rw [integral_add hpr h2,integral_add hpI hrI,integral_const_mul,hre]
    ring
  have hCross' : |(∫ t in I₀, X t).re| ≤ K*T*L^3 := by
    have hc := hCross M T hT₁ hM hMT
    rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] at hc
    exact (Complex.abs_re_le_norm _).trans hc
  have hHP : |(∫ t in I₀, ‖H t‖^2)-(∫ t in I₀, ‖P t‖^2)| ≤ (A+2*K)*T*L^3 := by
    rw [hEq]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (add_le_add hR (mul_le_mul_of_nonneg_left hCross' (by norm_num))).trans_eq (by ring)
  rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] at hP ⊢
  rw [show (4*Real.pi^2)⁻¹*T*(Real.log T)^4/2 = O by dsimp [O]; ring] at hP
  exact (abs_sub_le _ (∫ t in I₀, ‖P t‖^2) _).trans ((add_le_add hHP hP).trans_eq (by ring))

end Legendre.Zeta
