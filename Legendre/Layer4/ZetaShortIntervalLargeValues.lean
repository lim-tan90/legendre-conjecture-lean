/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.ZetaFourthMomentShortInterval

@[expose] public section
namespace Legendre.Density

open MeasureTheory Set

/-- A nonnegative first-moment surplus over a threshold forces a positive
measure of superlevel values, quantified by the second moment. -/
theorem sq_integral_sub_threshold_le_measure_mul_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hn : ∀ a, 0 ≤ f a)
    (hfi : Integrable f μ) (hf₂ : Integrable (fun a => f a^2) μ)
    {u : ℝ} (hu : 0 ≤ u) (hsurplus : u*μ.real univ ≤ ∫ a, f a ∂μ) :
    ((∫ a, f a ∂μ)-u*μ.real univ)^2 ≤
      μ.real {a | u ≤ f a}*(∫ a, f a^2 ∂μ) := by
  let S := {a | u ≤ f a}
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  have hcomp : (∫ a in Sᶜ, f a ∂μ) ≤ u*μ.real univ := by
    have h₁ : (∫ a in Sᶜ, f a ∂μ) ≤ ∫ _a in Sᶜ, u ∂μ :=
      setIntegral_mono_on hfi.integrableOn (integrable_const u).integrableOn hS.compl
        (fun _ h => le_of_not_ge h)
    rw [setIntegral_const,smul_eq_mul] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_right
      (measureReal_mono (subset_univ Sᶜ)) hu).trans_eq (mul_comm _ _))
  have hSfirst : (∫ a, f a ∂μ)-u*μ.real univ ≤ ∫ a in S, f a ∂μ := by
    have hh := integral_add_compl hS hfi
    linarith only [hh,hcomp]
  let ν := μ.restrict S
  have hC := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (f := f) (g := fun _ => 1)
    (by norm_num [Real.holderConjugate_iff] : Real.HolderConjugate 2 2)
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall fun _ => zero_le_one)
    (by simpa using (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf₂.integrableOn :
      MemLp f (ENNReal.ofReal 2) ν)
    (by simpa using (memLp_const (μ := ν) (p := 2) (1 : ℝ)) :
      MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal 2) ν)
  have hmeasure : ν.real univ = μ.real S := by simp [ν,measureReal_def,Measure.restrict_apply]
  have hCS : (∫ a in S, f a ∂μ) ≤ √(μ.real S)*√(∫ a in S, f a^2 ∂μ) := by
    simpa only [← Real.sqrt_eq_rpow,Real.rpow_two,mul_one,one_pow,integral_const,
      hmeasure,smul_eq_mul,one_mul,mul_comm] using hC
  have hFull : (∫ a in S, f a^2 ∂μ) ≤ ∫ a, f a^2 ∂μ :=
    setIntegral_le_integral hf₂ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hSnon : 0 ≤ ∫ a in S, f a^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hFullnon := hSnon.trans hFull
  have hSCS := hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFull)
    (Real.sqrt_nonneg (μ.real S)))
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hsurplus) (hSfirst.trans hSCS) 2
  rw [mul_pow,Real.sq_sqrt (measureReal_nonneg),Real.sq_sqrt hFullnon] at hs
  exact hs

end Legendre.Density

namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- The second moment on a moving interval has main term `H log T`
with an error uniform in all lengths up to its initial height. -/
theorem zeta_second_moment_short_interval_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : ℝ, 2 ≤ T → 0 ≤ H → H ≤ T →
      |(∫ t : ℝ in T..T+H, ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2)-H*Real.log T| ≤ C*T := by
  obtain ⟨B,hB,hGlobal⟩ := zeta_second_moment_linear_error
  refine ⟨3*B+2,by positivity,?_⟩
  intro T H hT hH hHT
  let U := T+H
  have hTU : T ≤ U := le_add_of_nonneg_right hH
  have hUT : U ≤ 2*T := by dsimp [U]; linarith only [hHT]
  have ht : 0 < T := by linarith only [hT]
  have hu := ht.trans_le hTU
  have hd : 0 ≤ Real.log U-Real.log T := sub_nonneg.mpr (Real.log_le_log ht hTU)
  have hlog : Real.log U-Real.log T ≤ H/T := by
    rw [← Real.log_div hu.ne' ht.ne']
    calc
      _ ≤ U/T-1 := Real.log_le_sub_one_of_pos (div_pos hu ht)
      _ = _ := by dsimp only [U]; field_simp; ring
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2
  let A : ℝ → ℝ := fun t => ∫ u in 0..t, f u
  let J := ∫ t in T..U, f t
  have hf : Continuous f := zeta_critical_continuous.norm.pow 2
  have hJ : A T+J = A U := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 T) (hf.intervalIntegrable (μ := volume) T U)
  have he : J-H*Real.log T =
      ((A U-U*Real.log U)-(A T-T*Real.log T))+U*(Real.log U-Real.log T) := by
    rw [← hJ]
    dsimp only [U]
    ring
  have hE : |(A U-U*Real.log U)-(A T-T*Real.log T)| ≤ (3*B)*T := by
    have hEU : |A U-U*Real.log U| ≤ B*(2*T) :=
      (hGlobal U (hT.trans hTU)).trans (mul_le_mul_of_nonneg_left hUT hB.le)
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ B*(2*T)+B*T := add_le_add hEU (hGlobal T hT)
      _ = _ := by ring
  have hF : |U*(Real.log U-Real.log T)| ≤ 2*T := by
    rw [abs_of_nonneg (mul_nonneg hu.le hd)]
    calc
      _ ≤ (2*T)*(H/T) := mul_le_mul hUT hlog hd (by positivity)
      _ = 2*H := by field_simp
      _ ≤ _ := by linarith only [hHT]
  change |J-H*Real.log T| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hE hF).trans_eq (by ring))

/-- The measure of ordinates at which the squared critical-line zeta norm
exceeds one quarter of the logarithm of the initial height. The interval is
closed, and its endpoint convention does not change the measure. -/
noncomputable def zetaShortIntervalLargeValueMeasure (T H : ℝ) : ℝ :=
  volume.real {t ∈ Icc T (T+H) |
    Real.log T/4 ≤ ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2}

/-- The local second and fourth moments bound the measure of large values.
One pair of absolute constants works down to a constant times `T / log T`. -/
theorem zeta_short_interval_large_value_measure_cubic_bound :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ T H : ℝ, 2 ≤ T → 1 ≤ Real.log T →
      H ≤ T → D*T ≤ H*Real.log T →
      H^2 ≤ K*zetaShortIntervalLargeValueMeasure T H*
        (H*(Real.log T)^2+T*(Real.log T)) := by
  obtain ⟨B,hB,hSecond⟩ := zeta_second_moment_short_interval_remainder
  obtain ⟨C,hC,hFourth⟩ := zeta_fourth_moment_short_interval_cubic_relative_error
  let q : ℝ := (2*Real.pi^2)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨4*(q+C),4*B,by positivity,by positivity,?_⟩
  intro T H hT hL hHT hD
  let L := Real.log T
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hTp : 0 < T := by linarith only [hT]
  have hHL : 0 < H*L := (by positivity : 0 < 4*B*T).trans_le hD
  have hH : 0 < H := pos_of_mul_pos_left hHL hLp.le
  let I₀ := Icc T (T+H)
  let μ := volume.restrict I₀
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ,I₀,Real.volume_Icc]⟩
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^2
  have hf : Continuous f := zeta_critical_continuous.norm.pow 2
  let I₂ := ∫ t, f t ∂μ
  let I₄ := ∫ t, f t^2 ∂μ
  let u := L/4
  let V := zetaShortIntervalLargeValueMeasure T H
  have hV : μ.real {t | u ≤ f t} = V := by
    change (volume.restrict I₀).real {t | u ≤ f t} = V
    rw [measureReal_def,Measure.restrict_apply (measurableSet_le measurable_const hf.measurable)]
    change (volume ({t | u ≤ f t} ∩ I₀)).toReal =
      (volume (I₀ ∩ {t | u ≤ f t})).toReal
    rw [inter_comm]
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hlen : μ.real univ = H := by
    simp [μ,I₀,measureReal_def,Measure.restrict_apply,Real.volume_Icc,hH.le]
  have hab : T ≤ T+H := le_add_of_nonneg_right hH.le
  have hI₂ : (3/4)*H*L ≤ I₂ := by
    have h := (abs_le.mp (hSecond T H hT hH.le hHT)).1
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at h
    change -(B*T) ≤ I₂-H*L at h
    linarith only [h,hD]
  have hSurplus : H*L/2 ≤ I₂-u*μ.real univ := by
    rw [hlen]
    dsimp [u]
    linarith only [hI₂]
  have h4 : I₄ ≤ q*H*L^4+C*T*L^3 := by
    have hdd : 0 < H*L^4 := by positivity
    have h := (abs_le.mp (hFourth T H hT hL hH hHT)).2
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at h
    have hIntegral : (∫ t in Icc T (T+H),
        ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖^4) = I₄ := by
      simp only [I₄,f,μ,I₀,← pow_mul,show (2 : ℕ)*2=4 by decide]
    rw [hIntegral] at h
    change I₄/(H*L^4)-1/(2*Real.pi^2) ≤ C*(T/H)*L^(-1 : ℝ) at h
    rw [sub_le_iff_le_add] at h
    have hh := (div_le_iff₀ hdd).1 h
    have hpower : L^(-1 : ℝ)*L^4 = L^3 := by
      rw [Real.rpow_neg_one]
      field_simp
    refine hh.trans_eq ?_
    rw [add_mul]
    calc
      _ = C*T*(L^(-1 : ℝ)*L^4)+q*H*L^4 := by
        dsimp [q]
        field_simp
      _ = _ := by rw [hpower]; ring
  have hMeas := sq_integral_sub_threshold_le_measure_mul_integral_sq (μ := μ)
    hf.measurable (fun _ => sq_nonneg _) hf.continuousOn.integrableOn_Icc
    (hf.pow 2).continuousOn.integrableOn_Icc (show 0 ≤ u by dsimp [u]; positivity)
    (sub_nonneg.mp ((by positivity : 0 ≤ H*L/2).trans hSurplus))
  change (I₂-u*μ.real univ)^2 ≤ μ.real {t | u ≤ f t}*I₄ at hMeas
  rw [hV] at hMeas
  have hweighted : (H*L/2)^2 ≤ V*I₄ :=
    (pow_le_pow_left₀ (by positivity) hSurplus 2).trans hMeas
  have hIupper : I₄ ≤ (q+C)*((H*L^2+T*L)*L^2) := by
    refine h4.trans ?_
    have h₁ : 0 ≤ C*(H*L^4) := by positivity
    have h₂ : 0 ≤ q*(T*(L^2*L)) := by positivity
    linear_combination h₁+h₂
  have hh := hweighted.trans (mul_le_mul_of_nonneg_left hIupper hV0)
  change H^2 ≤ 4*(q+C)*V*(H*L^2+T*L)
  apply le_of_mul_le_mul_right (a := L^2/4) _ (by positivity)
  calc
    _ = (H*L/2)^2 := by ring
    _ ≤ V*((q+C)*((H*L^2+T*L)*L^2)) := hh
    _ = _ := by ring

/-- Compatibility with the earlier bound for large values. -/
theorem zeta_short_interval_large_value_measure_bound :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ T H : ℝ, 2 ≤ T → 1 ≤ Real.log T →
      H ≤ T → D*T ≤ H*Real.log T →
      H^2 ≤ K*zetaShortIntervalLargeValueMeasure T H*
        (H*(Real.log T)^2+T*(Real.log T)^(3/2 : ℝ)) := by
  obtain ⟨K,D,hK,hD,h⟩ := zeta_short_interval_large_value_measure_cubic_bound
  refine ⟨K,D,hK,hD,?_⟩
  intro T H hT hL hHT hDT
  have ht : 0 ≤ T := by linarith
  exact (h T H hT hL hHT hDT).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_one_le hL (by norm_num : (1 : ℝ) ≤ 3/2)) ht) _)
    (mul_nonneg hK.le measureReal_nonneg))

/-- At a sufficiently large constant multiple of T/log T the large-value
set already occupies at least a constant times H/(log T)². -/
theorem zeta_short_interval_large_value_measure_inverse_log :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ T H : ℝ, 2 ≤ T → 1 ≤ Real.log T →
      D*T ≤ H*Real.log T → H ≤ T →
      c*H/(Real.log T)^2 ≤ zetaShortIntervalLargeValueMeasure T H := by
  obtain ⟨K,D,hK,hD,h⟩ := zeta_short_interval_large_value_measure_cubic_bound
  refine ⟨(2*K)⁻¹,max 1 D,by positivity,le_max_left _ _,?_⟩
  intro T H hT₂ hL hlo hhi
  let L := Real.log T
  have hTp : 0 < T := by linarith
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hDTH : D*T ≤ H*L :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 D) hTp.le).trans hlo
  have hTH : T ≤ H*L := (le_mul_of_one_le_left hTp.le (le_max_left 1 D)).trans hlo
  have hHp : 0 < H := pos_of_mul_pos_left (hTp.trans_le hTH) hLp.le
  let V := zetaShortIntervalLargeValueMeasure T H
  have hV : 0 ≤ V := measureReal_nonneg
  have hFourth : T*L ≤ H*L^2 :=
    (mul_le_mul_of_nonneg_right hTH hLp.le).trans_eq (by ring)
  have hBound : H^2 ≤ K*V*(2*(H*L^2)) :=
    (h T H hT₂ hL hhi hDTH).trans
      (mul_le_mul_of_nonneg_left ((add_le_add_right hFourth _).trans_eq (by ring)) (by positivity))
  change (2*K)⁻¹*H/L^2 ≤ V
  rw [mul_comm ((2*K)⁻¹),← div_eq_mul_inv,div_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a := H) _ hHp
  simpa only [pow_two] using hBound.trans_eq (by ring)

/-- For every sufficiently high interval of length at least
`T / √(log T)`, the large-value set has measure at least a constant
times the length divided by the square of the logarithm. -/
theorem zeta_short_interval_large_value_measure_log_window :
    ∃ c T₀ : ℝ, 0 < c ∧ 2 ≤ T₀ ∧ ∀ T H : ℝ, T₀ ≤ T →
      T/√(Real.log T) ≤ H → H ≤ T →
      c*H/(Real.log T)^2 ≤ zetaShortIntervalLargeValueMeasure T H := by
  obtain ⟨c,D,hc,hD₁,h⟩ := zeta_short_interval_large_value_measure_inverse_log
  have hD := zero_lt_one.trans_le hD₁
  let T₀ := max 2 (Real.exp ((D+1)^2))
  refine ⟨c,T₀,hc,le_max_left _ _,?_⟩
  intro T H hT hlo hhi
  let L := Real.log T
  have hT₂ : 2 ≤ T := (le_max_left _ _).trans hT
  have hTp : 0 < T := by linarith only [hT₂]
  have hDlog : (D+1)^2 ≤ L := by
    change (D+1)^2 ≤ Real.log T
    rw [← Real.log_exp ((D+1)^2)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hL : 1 ≤ L := by nlinarith only [hDlog,hD,sq_nonneg D]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hRoot : D+1 ≤ √L := by
    rw [← Real.sqrt_sq (show 0 ≤ D+1 by positivity)]
    exact Real.sqrt_le_sqrt hDlog
  have hTH : T ≤ H*√L := (div_le_iff₀ (Real.sqrt_pos.2 hLp)).1 hlo
  have hDTH : D*T ≤ H*L := by
    calc
      _ ≤ D*(H*√L) := mul_le_mul_of_nonneg_left hTH hD.le
      _ ≤ √L*(H*√L) := mul_le_mul_of_nonneg_right (by linarith only [hRoot]) (hTp.le.trans hTH)
      _ = _ := by rw [mul_left_comm,← pow_two,Real.sq_sqrt hLp.le]
  exact h T H hT₂ hL hDTH hhi

end Legendre.Zeta
