/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.ZetaFourthMomentShellRemainder

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Density.Moment

/-- Ingham's critical-line fourth-moment main term with an error of
order `T (1 + log T)^3`, uniformly for `T ≥ 2`. -/
theorem zeta_fourth_moment_ingham_cubic_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |(∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        T*(Real.log T)^4/(2*Real.pi^2)| ≤ C*T*(1+Real.log T)^3 := by
  obtain ⟨C₁,T₀,hC₁,hT₀,hShell⟩ := zeta_fourth_moment_shell_cubic_remainder
  obtain ⟨C₂,hC₂,hCoarse⟩ := zeta_fourth_moment_log_four
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4
  have hf : Continuous f := zeta_critical_continuous.norm.pow 4
  let q : ℝ := (2*Real.pi^2)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  let L : ℝ → ℝ := fun t => 1+Real.log t
  let A : ℝ → ℝ := fun T => ∫ t in 0..T, f t
  let F : ℝ → ℝ := fun T => q*T*(Real.log T)^4
  let D : ℝ := C₁+2*q*Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  let B : ℝ := 2*D+(C₂+q)*(L (2*T₀))
  have hL {T : ℝ} (hT : 1 ≤ T) : 1 ≤ L T := by
    dsimp [L]
    linarith only [Real.log_nonneg hT]
  have hbaseL : 0 < L (2*T₀) := zero_lt_one.trans_le (hL (by linarith only [hT₀]))
  have hB : 0 < B := by dsimp only [B]; positivity
  have hstep (T : ℝ) (hT : 2*T₀ ≤ T) :
      |(A T-F T)-(A (T/2)-F (T/2))| ≤ D*T*(L T)^3 := by
    have hh : T₀ ≤ T/2 := by linarith only [hT]
    have ht : 2 ≤ T/2 := hT₀.trans hh
    have hTp : 0 < T := by linarith only [ht]
    have hhalf : T/2 ≤ T := by linarith only [ht]
    have hlog := Real.log_le_log (by positivity : 0 < T/2) hhalf
    have hdiff : |Real.log T-Real.log (T/2)| ≤ Real.log 2 := by
      rw [Real.log_div hTp.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      rw [show Real.log T-(Real.log T-Real.log 2)=Real.log 2 by ring,
        abs_of_nonneg (by positivity)]
    have hp := abs_fourth_pow_sub_le (Real.log_nonneg (by linarith only [ht] : 1 ≤ T))
      (Real.log_nonneg (by linarith only [ht] : 1 ≤ T/2))
      (show Real.log T ≤ L T by dsimp [L]; linarith)
      (hlog.trans (show Real.log T ≤ L T by dsimp [L]; linarith)) hdiff
    let J := ∫ t in T/2..T, f t
    let Q := q*T/2*(Real.log T)^4
    have hJ : |J-Q| ≤ C₁*T*(L T)^3 := by
      have h := hShell T (hh.trans hhalf)
      simpa only [J,Q,f,L,q,show (2*Real.pi^2)⁻¹*T/2*(Real.log T)^4=
        T*(Real.log T)^4/(4*Real.pi^2) by ring] using h
    have hF : Q-(F T-F (T/2)) = -(q*T/2)*((Real.log T)^4-(Real.log (T/2))^4) := by
      dsimp only [Q,F]
      ring
    have hQ : |Q-(F T-F (T/2))| ≤ (2*q*Real.log 2)*T*(L T)^3 := by
      rw [hF,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ q*T/2)]
      calc
        _ ≤ (q*T/2)*(4*Real.log 2*(L T)^3) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (2*q*Real.log 2)*T*(L T)^3 := by ring
    have hadd : A (T/2)+J = A T :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 (T/2))
        (hf.intervalIntegrable (μ := volume) (T/2) T)
    rw [show (A T-F T)-(A (T/2)-F (T/2))=(J-Q)+(Q-(F T-F (T/2))) by rw [← hadd]; ring]
    exact (abs_add_le _ _).trans ((add_le_add hJ hQ).trans_eq (by dsimp only [D]; ring))
  have hbase (T : ℝ) (hT : 2 ≤ T) (hmax : T ≤ 2*T₀) :
      |A T-F T| ≤ B*T*(L T)^3 := by
    have hTp : 0 < T := by linarith only [hT]
    have hTl : 1 ≤ T := by linarith only [hT]
    have hLp : 0 < L T := by linarith only [hL hTl]
    have hLmono : L T ≤ L (2*T₀) :=
      add_le_add_right (Real.log_le_log hTp hmax) 1
    have hA : 0 ≤ A T :=
      intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by dsimp [f]; positivity)
    have hF : 0 ≤ F T := by dsimp [F]; positivity
    have hpow : (Real.log T)^4 ≤ (L T)^4 :=
      pow_le_pow_left₀ (Real.log_nonneg hTl) (by dsimp [L]; linarith) _
    have hAu : A T ≤ C₂*T*(L T)^4 :=
      (hCoarse T hT).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hFu : F T ≤ q*T*(L T)^4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have hp : (L T)^4 = (L T)^3*L T := by ring
    have he : (C₂+q)*(L T) ≤ B := by
      calc
        _ ≤ (C₂+q)*(L (2*T₀)) :=
          mul_le_mul_of_nonneg_left hLmono (by positivity)
        _ ≤ _ := by dsimp only [B]; linarith only [hD]
    calc
      _ ≤ A T+F T := by
        have h := abs_add_le (A T) (-F T)
        rwa [← sub_eq_add_neg,abs_of_nonneg hA,abs_neg,abs_of_nonneg hF] at h
      _ ≤ (C₂+q)*T*(L T)^4 := (add_le_add hAu hFu).trans_eq (by ring)
      _ = ((C₂+q)*(L T))*(T*(L T)^3) := by rw [hp]; ring
      _ ≤ B*(T*(L T)^3) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  have hmain : ∀ n : ℕ, ∀ T : ℝ, ⌈T⌉₊=n → 2 ≤ T →
      |A T-F T| ≤ B*T*(L T)^3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hn hT
      by_cases hh : 2*T₀ ≤ T
      · have ht : 2 ≤ T/2 := by linarith only [hh,hT₀]
        have hTp : 0 < T := by linarith only [hT]
        have hTl : T/2 ≤ T := by linarith only [hT]
        have hceil : ⌈T/2⌉₊ < n := by
          exact_mod_cast calc
            (⌈T/2⌉₊ : ℝ) < T/2+1 := Nat.ceil_lt_add_one (by positivity)
            _ ≤ T := by linarith only [ht]
            _ ≤ (n : ℝ) := hn ▸ Nat.le_ceil T
        have hPrev := ih _ hceil (T/2) rfl ht
        have hLp : (L (T/2))^3 ≤ (L T)^3 :=
          pow_le_pow_left₀ (by linarith only [hL (show 1 ≤ T/2 by linarith only [ht])])
            (add_le_add_right (Real.log_le_log (by positivity) hTl) 1) 3
        have hDB : D+B/2 ≤ B := by dsimp only [B]; linarith only
          [show 0 ≤ (C₂+q)*(L (2*T₀)) by positivity]
        calc
          _ ≤ |(A T-F T)-(A (T/2)-F (T/2))|+|A (T/2)-F (T/2)| := by
            have h := abs_add_le ((A T-F T)-(A (T/2)-F (T/2))) (A (T/2)-F (T/2))
            rwa [sub_add_cancel] at h
          _ ≤ D*T*(L T)^3+B*(T/2)*(L (T/2))^3 :=
            add_le_add (hstep T hh) hPrev
          _ ≤ D*T*(L T)^3+B*(T/2)*(L T)^3 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hLp (show 0 ≤ B*(T/2) by positivity)) _
          _ = (D+B/2)*(T*(L T)^3) := by ring
          _ ≤ B*(T*(L T)^3) :=
            mul_le_mul_of_nonneg_right hDB (mul_nonneg hTp.le (pow_nonneg (by linarith only [hL (show 1 ≤ T by linarith only [hT])]) _))
          _ = _ := by ring
      · exact hbase T hT (le_of_not_ge hh)
  refine ⟨B,hB,fun T hT => ?_⟩
  simpa only [A,F,L,f,q,show ∀ T : ℝ, (2*Real.pi^2)⁻¹*T*(Real.log T)^4=
    T*(Real.log T)^4/(2*Real.pi^2) by intro t; ring] using hmain ⌈T⌉₊ T rfl hT

/-- Compatibility with the earlier seven-halves estimate. -/
theorem zeta_fourth_moment_ingham_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |(∫ t : ℝ in 0..T, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4)-
        T*(Real.log T)^4/(2*Real.pi^2)| ≤ C*T*(1+Real.log T)^(7/2 : ℝ) := by
  obtain ⟨C,hC,h⟩ := zeta_fourth_moment_ingham_cubic_remainder
  refine ⟨C,hC,?_⟩
  intro T hT
  apply (h T hT).trans
  have ht : 1 ≤ T := by linarith
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (zero_le_one.trans ht))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Real.log_nonneg ht)) (by norm_num)

end Legendre.Zeta
