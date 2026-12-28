/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiPhaseAssembly
public import Legendre.Layer4.FourthMoment.XiReflectedRemainder

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set

/-- Ingham's leading term on a dyadic shell with a cubic-log error.
Both the ordinary and reflected mixed terms have been estimated. -/
theorem zeta_fourth_moment_shell_cubic_remainder :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ in T/2..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        T*(Real.log T)^4/(4*Real.pi^2)| ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨a,D,T₁,_,hD,hT₁,hCut⟩ := exists_fourthMoment_rectangle_cutoffs
  obtain ⟨B,T₂,hB,hT₂,hMain⟩ := zeta_fourth_moment_shell_sub_mixed_le D hD
  obtain ⟨K,hK,hMixed⟩ := norm_integral_xiSmoothed_mul_phase_polynomial_le
  refine ⟨B+64*K*(1+D)^3,max T₁ T₂,by positivity,hT₁.trans (le_max_left _ _),?_⟩
  intro T hT
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hT
  have ht : 1 ≤ T := by linarith only [h₁,hT₁]
  have ht' := zero_lt_one.trans_le ht
  let M := ⌊a*T⌋₊
  let N := fourthMomentContourCutoff T
  let L := 1+Real.log T
  obtain ⟨hm,hmt,hl,hlo,hhi,hd,he,hgap⟩ := hCut T h₁
  have hTN : T ≤ (N : ℝ) := by linarith only [hlo,ht]
  have hmn := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hm) (hmt.trans hTN)
  have hGap (t : ℝ) (h : t ∈ Icc (T/2) T) : 1+2*Real.log M ≤ xiCriticalFrequency t := by
    linarith only [hgap t h,hmn]
  let X := ∫ t : ℝ in T/2..T, xiCriticalPhase t*
    xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)*xiCriticalPolynomial M t
  let E := (∫ t : ℝ in T/2..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
    T*(Real.log T)^4/(4*Real.pi^2)
  have hE : |E-4*X.re| ≤ B*T*L^3 := hMain T M N h₂ hm hmt hl hlo hhi hd he hGap
  have hL : 1+Real.log N ≤ (1+D)*L := by
    dsimp only [L]
    linarith only [(abs_le.mp he).2,mul_nonneg hD.le (Real.log_nonneg ht)]
  have hX : |X.re| ≤ K*(16*T)*((1+D)*L)^3 := by
    apply (Complex.abs_re_le_norm _).trans
    apply (hMixed M N T ht hm hmt hlo hhi hgap).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hhi hK.le)
      (pow_le_pow_left₀ (by linarith only [hl]) hL _) (by positivity) (by positivity)
  change |E| ≤ (B+64*K*(1+D)^3)*T*L^3
  have h := abs_add_le (E-4*X.re) (4*X.re)
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  exact h.trans ((add_le_add hE (mul_le_mul_of_nonneg_left hX (by norm_num))).trans_eq (by ring))

end Legendre.Zeta
