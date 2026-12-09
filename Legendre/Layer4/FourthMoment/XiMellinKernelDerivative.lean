/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.GammaBounds.DigammaVerticalDifference
public import Legendre.GammaBounds.GammaRealVerticalDerivative
public import Legendre.Layer4.FourthMoment.XiSignedKernel
public import Legendre.Layer4.FourthMoment.WeightedPrimitive

@[expose] public section
namespace Legendre.Zeta

open Complex Density.GammaBounds Density.Moment

private theorem critical_line_hasDerivAt (t : ℝ) :
    HasDerivAt (fun y : ℝ => (1/2 : ℂ)+(y : ℂ)*I) I t := by
  simpa only [id_eq,ofReal_one,one_mul] using
    (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (1/2 : ℂ)

private theorem xiPolynomialRatio_vertical_hasDerivAt (t : ℝ) (w : ℂ) :
    let s := (1/2 : ℂ)+(t : ℂ)*I
    let R := fun z : ℂ => (z+w)*(z+w-1)/(z*(z-1))
    HasDerivAt (fun y : ℝ => R ((1/2 : ℂ)+(y : ℂ)*I))
      ((-I*w)/(s^2)*(1+w/(s-1))+(-I*w)/((s-1)^2)*(1+w/s)) t := by
  dsimp only
  let s := fun y : ℝ => (1/2 : ℂ)+(y : ℂ)*I
  have hs₀ (y : ℝ) : s y ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [s] at h
  have hs₁ (y : ℝ) : s y-1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [s] at h
  have hs : HasDerivAt s I t := critical_line_hasDerivAt t
  have hd := (((hs.inv (hs₀ t)).const_mul w).const_add 1).mul
    ((((hs.sub_const 1).inv (hs₁ t)).const_mul w).const_add 1)
  have he (y : ℝ) : (s y+w)*(s y+w-1)/(s y*(s y-1)) =
      (1+w*(s y)⁻¹)*(1+w*(s y-1)⁻¹) := by
    field_simp [hs₀ y,hs₁ y]
    ring
  change HasDerivAt (fun y : ℝ => (s y+w)*(s y+w-1)/(s y*(s y-1)))
    ((-I*w)/(s t)^2*(1+w/(s t-1))+(-I*w)/(s t-1)^2*(1+w/s t)) t
  simp_rw [he]
  convert hd using 1
  simp only [Pi.inv_apply,div_eq_mul_inv]
  ring

private noncomputable def xiPolynomialRatio (s w : ℂ) : ℂ :=
  (s+w)*(s+w-1)/(s*(s-1))

private noncomputable def xiPolynomialRatioVerticalFactor (s w : ℂ) : ℂ :=
  (-I)/s^2*(1+w/(s-1))+(-I)/(s-1)^2*(1+w/s)

private theorem xiMellinKernel_vertical_hasDerivAt (t : ℝ) {w : ℂ}
    (hw : -(1/4 : ℝ) ≤ w.re) (hw₀ : w ≠ 0) :
    let s := (1/2 : ℂ)+(t : ℂ)*I
    let P := xiPolynomialRatio s w
    let D := xiPolynomialRatioVerticalFactor s w
    let Δ := Complex.digamma ((s+w)/2)-Complex.digamma (s/2)
    HasDerivAt (fun y : ℝ => xiMellinKernel ((1/2 : ℂ)+(y : ℂ)*I) w)
      ((2*P*D+P^2*I*(Δ/w))*gammaSquareGaussianWeight s w) t := by
  dsimp only
  let s := (1/2 : ℂ)+(t : ℂ)*I
  let P := xiPolynomialRatio s w
  let D := xiPolynomialRatioVerticalFactor s w
  let Δ := Complex.digamma ((s+w)/2)-Complex.digamma (s/2)
  let W := gammaSquareGaussianWeight s w
  have hp : HasDerivAt (fun y : ℝ => xiPolynomialRatio ((1/2 : ℂ)+(y : ℂ)*I) w) (w*D) t := by
    have he : w*D = (-I*w)/s^2*(1+w/(s-1))+(-I*w)/(s-1)^2*(1+w/s) := by
      dsimp only [D,xiPolynomialRatioVerticalFactor]
      ring
    rw [he]
    exact xiPolynomialRatio_vertical_hasDerivAt t w
  have hg : HasDerivAt (fun y : ℝ => gammaSquareGaussianWeight ((1/2 : ℂ)+(y : ℂ)*I) w)
      (I*Δ*W) t :=
    gammaSquareGaussianWeight_vertical_hasDerivAt (by norm_num) (by
      simp only [add_re]
      norm_num
      linarith only [hw]) t
  change HasDerivAt (fun y : ℝ => xiMellinKernel ((1/2 : ℂ)+(y : ℂ)*I) w)
    ((2*P*D+P^2*I*(Δ/w))*W) t
  convert ((hp.pow 2).mul hg).div_const w using 1
  · rfl
  · simp only [Nat.reduceSub,pow_one,Pi.pow_apply,Nat.cast_ofNat]
    change (2*P*D+P^2*I*(Δ/w))*W =
      ((2*P*(w*D))*W+P^2*(I*Δ*W))/w
    field_simp [hw₀]

private theorem gaussian_absorb_fifth (u : ℝ) :
    (1+|u|)^5*Real.exp (-(u^2)/2) ≤ 1024*momentGaussian u := by
  have hE := Real.add_one_le_exp (|u|^2/20)
  have h : 1+|u| ≤ 4*Real.exp (|u|^2/20) := by
    nlinarith only [hE,sq_nonneg (|u|-5/2)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h 5) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add,momentGaussian,sq_abs]
  norm_num
  ring

private theorem norm_critical_digamma_difference_div_le (t : ℝ) {w : ℂ}
    (hw : -(1/4 : ℝ) ≤ w.re) (hw₀ : w ≠ 0) :
    let s := (1/2 : ℂ)+(t : ℂ)*I
    ‖(Complex.digamma ((s+w)/2)-Complex.digamma (s/2))/w‖ ≤
      226*(1+|w.im|)/(1+|t|) := by
  dsimp only
  let s := (1/2 : ℂ)+(t : ℂ)*I
  let Y := max 0 (|t|/2-|w.im|/2)
  have hY : 0 ≤ Y := le_max_left _ _
  have hY₀ : |t|/2-|w.im|/2 ≤ Y := le_max_right _ _
  have hs : 1/8 ≤ (s/2).re := by norm_num [s]
  have hsw : 1/8 ≤ ((s+w)/2).re := by norm_num [s]; linarith only [hw]
  have hsi : (s/2).im = t/2 := by norm_num [s]
  have hswi : ((s+w)/2).im = (t+w.im)/2 := by norm_num [s]
  have hY₁ : Y ≤ |(s/2).im| := by
    rw [hsi,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact max_le (by positivity) (sub_le_self _ (by positivity))
  have hY₂ : Y ≤ |((s+w)/2).im| := by
    rw [hswi,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    have h := abs_sub_abs_le_abs_add t w.im
    exact max_le (by positivity) (by linarith only [h])
  have hdiff := norm_digamma_sub_le_div_height hY hsw hs hY₂ hY₁
  have he : ‖(s+w)/2-s/2‖ = ‖w‖/2 := by
    rw [show (s+w)/2-s/2 = w/2 by ring,norm_div]
    norm_num
  rw [he] at hdiff
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
  have hp : 0 < 1+Y := by positivity
  have hR : 1+|t| ≤ 2*(1+Y)*(1+|w.im|) := by
    nlinarith only [hY₀,hY,abs_nonneg w.im,mul_nonneg hY (abs_nonneg w.im)]
  rw [norm_div]
  calc
    _ ≤ (226*(‖w‖/2)/(Y+1))/‖w‖ := div_le_div_of_nonneg_right hdiff hnorm.le
    _ = 113/(Y+1) := by field_simp [hnorm.ne']; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hR]

private theorem norm_inv_le_of_abs_re_eq_half {z : ℂ} (hre : |z.re| = 1/2) :
    ‖z⁻¹‖ ≤ 2 ∧ ‖z⁻¹‖ ≤ 3/(1+|z.im|) := by
  have hr := Complex.abs_re_le_norm z
  have hi := Complex.abs_im_le_norm z
  rw [hre] at hr
  have hp : 0 < ‖z‖ := (by norm_num : (0 : ℝ)<1/2).trans_le hr
  rw [norm_inv]
  constructor
  · calc
      _ ≤ (1/2 : ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num)).2 hr
      _ = _ := by norm_num
  · apply (le_div_iff₀ (by positivity : 0 < 1+|z.im|)).2
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hp).2 (by linarith only [hr,hi])

/-- The normalized Mellin kernel gains one inverse height on
differentiation along the critical line, uniformly on the signed strip. -/
theorem xiMellinKernel_vertical_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (t c u : ℝ), -(1/4 : ℝ) ≤ c → c ≤ 1 →
      ((c : ℂ)+(u : ℂ)*I) ≠ 0 →
      ‖deriv (fun y : ℝ => xiMellinKernel ((1/2 : ℂ)+(y : ℂ)*I)
          ((c : ℂ)+(u : ℂ)*I)) t‖ ≤
        C*(|t|/2+2)^c/(1+|t|)*momentGaussian u := by
  have hγ : 0 < gammaGaussianConstant := by unfold gammaGaussianConstant; positivity
  refine ⟨(20000*1024)*(Real.pi*gammaGaussianConstant),by positivity,?_⟩
  intro t c u hc₁ hc₂ hw₀
  let s := (1/2 : ℂ)+(t : ℂ)*I
  let w := (c : ℂ)+(u : ℂ)*I
  let P := xiPolynomialRatio s w
  let D := xiPolynomialRatioVerticalFactor s w
  let Δ := Complex.digamma ((s+w)/2)-Complex.digamma (s/2)
  let W := gammaSquareGaussianWeight s w
  let U := 1+|u|
  let A := 1+|t|
  let X := |t|/2+2
  let G := Real.pi*gammaGaussianConstant
  have hG : 0 < G := mul_pos Real.pi_pos hγ
  have hs : s.re = 1/2 := by simp [s]
  have hsi : s.im = t := by simp [s]
  have hwr : w.re = c := by simp [w]
  have hwi : w.im = u := by simp [w]
  have hU : 1 ≤ U := by dsimp [U]; linarith only [abs_nonneg u]
  have hA : 1 ≤ A := by dsimp [A]; linarith only [abs_nonneg t]
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hX : 0 < X := by dsimp [X]; positivity
  have hW : ‖W‖ ≤ G*X^c*Real.exp (-(u^2)/2) := by
    simpa only [W,hsi,hwr,hwi,G,X] using
      gammaSquareGaussianWeight_signed_bound hs (show -(1/4 : ℝ) ≤ w.re by rwa [hwr])
        (show w.re ≤ 1 by rwa [hwr])
  have hwn : ‖w‖ ≤ U := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [hwr,hwi] at h
    exact h.trans (add_le_add_left (abs_le.2 ⟨by linarith only [hc₁],hc₂⟩) _)
  have hP : ‖P‖ ≤ 9*U^2 := by
    have h₁ := (xi_polynomial_shift_ratio_le hs w)
    have h₂ : 1+2*‖w‖ ≤ 3*U := by linarith only [hwn,hU]
    exact h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ 2).trans_eq (by ring))
  have hs₁r : |(s-1).re| = 1/2 := by simp [hs,sub_re]; norm_num
  have hs₁i : (s-1).im = t := by simp [hsi]
  obtain ⟨hsn,hsn'⟩ := norm_inv_le_of_abs_re_eq_half (show |s.re| = 1/2 by simp [hs])
  obtain ⟨hs₁n,hs₁n'⟩ := norm_inv_le_of_abs_re_eq_half hs₁r
  rw [hsi] at hsn'
  rw [hs₁i] at hs₁n'
  have hv {v : ℂ} (hv : ‖v⁻¹‖ ≤ 2) : ‖1+w/v‖ ≤ 3*U := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,div_eq_mul_inv,norm_mul]
    have hh := mul_le_mul hwn hv (norm_nonneg _) hUp.le
    linarith only [hh,hU]
  have hq {v : ℂ} (hv : ‖v⁻¹‖ ≤ 3/A) : ‖(-I)/v^2‖ ≤ 9/A^2 := by
    rw [div_eq_mul_inv,← inv_pow,norm_mul,norm_neg,norm_I,one_mul,norm_pow]
    calc
      _ ≤ (3/A)^2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      _ = _ := by rw [div_pow]; norm_num
  have hD : ‖D‖ ≤ 54*U/A^2 := by
    unfold D xiPolynomialRatioVerticalFactor
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have h₁ := mul_le_mul (hq hsn') (hv hs₁n) (norm_nonneg _) (by positivity : 0 ≤ 9/A^2)
    have h₂ := mul_le_mul (hq hs₁n') (hv hsn) (norm_nonneg _) (by positivity : 0 ≤ 9/A^2)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hΔ : ‖Δ/w‖ ≤ 226*U/A := by
    have h := norm_critical_digamma_difference_div_le t (show -(1/4 : ℝ) ≤ w.re by rwa [hwr]) hw₀
    simpa only [Δ,s,hwi,U,A] using h
  have hFirst : ‖2*P*D‖ ≤ 972*(U^5/A) := by
    simp only [norm_mul,Complex.norm_ofNat]
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 2))
      hD (norm_nonneg _) (by positivity : 0 ≤ (2 : ℝ)*(9*U^2))
    have hMono : U^3/A^2 ≤ U^5/A :=
      div_le_div₀ (by positivity) (pow_le_pow_right₀ hU (by decide)) hAp
        (by simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ 2 by decide))
    calc
      _ ≤ (2*(9*U^2))*(54*U/A^2) := h₂
      _ = 972*(U^3/A^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMono (by norm_num)
  have hSecond : ‖P^2*I*(Δ/w)‖ ≤ 18306*(U^5/A) := by
    simp only [norm_mul,norm_pow,norm_I,mul_one]
    have h := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hP 2) hΔ
      (norm_nonneg _) (by positivity : 0 ≤ (9*U^2)^2)
    exact h.trans_eq (by ring)
  have hsum : ‖2*P*D+P^2*I*(Δ/w)‖ ≤ 20000*(U^5/A) := by
    refine (norm_add_le _ _).trans ((add_le_add hFirst hSecond).trans ?_)
    have h : 0 ≤ U^5/A := by positivity
    linarith only [h]
  have hderiv := (xiMellinKernel_vertical_hasDerivAt t (show -(1/4 : ℝ) ≤ w.re by rwa [hwr]) hw₀).deriv
  change deriv (fun y : ℝ => xiMellinKernel ((1/2 : ℂ)+(y : ℂ)*I) w) t =
    (2*P*D+P^2*I*(Δ/w))*W at hderiv
  change ‖deriv (fun y : ℝ => xiMellinKernel ((1/2 : ℂ)+(y : ℂ)*I) w) t‖ ≤
    (20000*1024)*G*X^c/A*momentGaussian u
  rw [hderiv,norm_mul]
  calc
    _ ≤ (20000*(U^5/A))*(G*X^c*Real.exp (-(u^2)/2)) :=
      mul_le_mul hsum hW (norm_nonneg _) (by positivity)
    _ = ((20000*G*X^c)/A)*(U^5*Real.exp (-(u^2)/2)) := by ring
    _ ≤ ((20000*G*X^c)/A)*(1024*momentGaussian u) :=
      mul_le_mul_of_nonneg_left (gaussian_absorb_fifth u) (by positivity)
    _ = _ := by ring

/-- With the contour point fixed in the signed strip, the kernel is smooth
as a function of the real height on the entire critical line. -/
theorem xiMellinKernel_critical_contDiff {w : ℂ} (hw : -(1/4 : ℝ) ≤ w.re) :
    ContDiff ℝ 1 (fun t : ℝ => xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) w) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let s := (1/2 : ℂ)+(t : ℂ)*I
  have hs : s.re = 1/2 := by simp [s]
  have hs₀ : s ≠ 0 := by intro he; simp [he] at hs
  have hs₁ : s-1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    rw [sub_re,hs,one_re,zero_re] at hh
    norm_num at hh
  have hpos : 0 < s.re := by rw [hs]; norm_num
  have hshift : 0 < (s+w).re := by rw [add_re,hs]; linarith only [hw]
  have hRatio : AnalyticAt ℂ (fun z : ℂ => xiPolynomialRatio z w) s :=
    ((analyticAt_id.add analyticAt_const).mul
      ((analyticAt_id.add analyticAt_const).sub analyticAt_const)).div
      (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)) (mul_ne_zero hs₀ hs₁)
  have hGamma : AnalyticAt ℂ (fun z : ℂ => gammaSquareGaussianWeight z w) s := by
    have hAdd : AnalyticAt ℂ (fun z : ℂ => z+w) s := analyticAt_id.add analyticAt_const
    have h₁ : AnalyticAt ℂ (fun z : ℂ => Gammaℝ (z+w)) s :=
      AnalyticAt.comp (f := fun z : ℂ => z+w) (x := s)
        (gammaReal_analytic_of_re_pos hshift) hAdd
    have h₂ := gammaReal_analytic_of_re_pos hpos
    exact ((h₁.div h₂ (Gammaℝ_ne_zero_of_re_pos hpos)).pow 2).mul analyticAt_const
  have ha : AnalyticAt ℂ (fun z : ℂ => xiMellinKernel z w) s :=
    ((hRatio.pow 2).mul hGamma).div_const
  have ha' : ContDiffAt ℝ 1 (fun z : ℂ => xiMellinKernel z w) s :=
    (ha.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hAffine : ContDiff ℝ 1 (fun y : ℝ => (1/2 : ℂ)+(y : ℂ)*I) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact ha'.comp t hAffine.contDiffAt

private theorem signed_shell_height_rpow_le {T t c : ℝ}
    (hT : 1 ≤ T) (ht : t ∈ Set.Icc (T/2) T) (hc₁ : -(1/4 : ℝ) ≤ c) (hc₂ : c ≤ 1) :
    (|t|/2+2)^c ≤ 4*T^c := by
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ T/2).trans ht.1
  rw [abs_of_nonneg ht₀]
  let X := t/2+2
  let R := X/T
  have hX : 0 < X := by dsimp [X]; positivity
  have hR₁ : (1/4 : ℝ) ≤ R := (le_div_iff₀ hTp).2 (by dsimp [X]; linarith only [ht.1])
  have hR₂ : R ≤ 4 := (div_le_iff₀ hTp).2 (by dsimp [X]; linarith only [ht.2,hT])
  have hR : 0 < R := (by norm_num : (0 : ℝ)<1/4).trans_le hR₁
  have hp : R^c ≤ 4 := by
    by_cases hh : 1 ≤ R
    · exact (Real.rpow_le_rpow_of_exponent_le hh hc₂).trans (by rwa [Real.rpow_one])
    · calc
        _ ≤ R^(-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hR (le_of_not_ge hh) (by linarith only [hc₁])
        _ ≤ (1/4 : ℝ)^(-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hR₁ (by norm_num)
        _ = _ := by norm_num
  change X^c ≤ 4*T^c
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hTp _)).1
  simpa only [R,Real.div_rpow hX.le hTp.le] using hp

/-- The signed contour bound with one height parameter on the entire shell. -/
theorem xiMellinKernel_signed_shell_bound {T t c : ℝ} (u : ℝ)
    (hT : 1 ≤ T) (ht : t ∈ Set.Icc (T/2) T) (hc₁ : -(1/4 : ℝ) ≤ c) (hc₂ : c ≤ 1)
    (hc₀ : c ≠ 0) :
    ‖xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)‖ ≤
      (4*(Real.pi*xiMellinConstant)/|c|)*T^c*momentGaussian u := by
  have h := xiMellinKernel_signed_line (s := (1/2 : ℂ)+(t : ℂ)*I) (by simp) c u hc₁ hc₂ hc₀
  have hIm : ((1/2 : ℂ)+(t : ℂ)*I).im = t := by simp
  rw [hIm] at h
  have hpow := signed_shell_height_rpow_le hT ht hc₁ hc₂
  have hB : 0 < Real.pi*xiMellinConstant := mul_pos Real.pi_pos xiMellinConstant_pos
  calc
    _ ≤ (Real.pi*xiMellinConstant/|c|)*(|t|/2+2)^c*momentGaussian u := h
    _ ≤ (Real.pi*xiMellinConstant/|c|)*(4*T^c)*momentGaussian u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (momentGaussian_pos u).le
    _ = _ := by ring

/-- On a dyadic height shell the endpoint and total variation of the
signed Mellin kernel cost the same height power as its pointwise bound. -/
theorem xiMellinKernel_vertical_variation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T c u : ℝ), 1 ≤ T → -(1/4 : ℝ) ≤ c → c ≤ 1 → c ≠ 0 →
      let k := fun t : ℝ => xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)
      ‖k T‖+(∫ t : ℝ in T/2..T, ‖deriv k t‖) ≤ (C/|c|)*T^c*momentGaussian u := by
  obtain ⟨D,hD,hderiv⟩ := xiMellinKernel_vertical_deriv_bound
  let B := Real.pi*xiMellinConstant
  have hB : 0 < B := mul_pos Real.pi_pos xiMellinConstant_pos
  refine ⟨4*(B+D),by positivity,?_⟩
  intro T c u hT hc₁ hc₂ hc₀
  dsimp only
  let w := (c : ℂ)+(u : ℂ)*I
  let k := fun t : ℝ => xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) w
  let G := momentGaussian u
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hG : 0 < G := momentGaussian_pos _
  have hAB : T/2 ≤ T := by linarith only [hTp]
  have hwr : w.re = c := by simp [w]
  have hw₀ : w ≠ 0 := by intro he; exact hc₀ (by rw [← hwr,he,zero_re])
  have hc : 0 < |c| := abs_pos.2 hc₀
  have hc' : |c| ≤ 1 := abs_le.2 ⟨by linarith only [hc₁],hc₂⟩
  have hkc : ContDiff ℝ 1 k := xiMellinKernel_critical_contDiff (hwr.symm ▸ hc₁)
  have hEnd : ‖k T‖ ≤ (4*B/|c|)*T^c*G :=
    xiMellinKernel_signed_shell_bound u hT ⟨hAB,le_rfl⟩ hc₁ hc₂ hc₀
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (T/2) T) :
      ‖deriv k t‖ ≤ (8*D*T^c/T)*G := by
    have ht₀ : 0 ≤ t := (by positivity : 0 ≤ T/2).trans ht.1
    have hY : T/2 ≤ 1+|t| := by rw [abs_of_nonneg ht₀]; linarith only [ht.1]
    have hPow := signed_shell_height_rpow_le hT ht hc₁ hc₂
    calc
      _ ≤ D*(|t|/2+2)^c/(1+|t|)*G := hderiv t c u hc₁ hc₂ hw₀
      _ ≤ D*(4*T^c)/(T/2)*G :=
        mul_le_mul_of_nonneg_right
          (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hPow hD.le) (by positivity) hY) hG.le
      _ = _ := by ring
  have hVar : (∫ t : ℝ in T/2..T, ‖deriv k t‖) ≤ 4*D*T^c*G := by
    calc
      _ ≤ ∫ _t : ℝ in T/2..T, (8*D*T^c/T)*G :=
        intervalIntegral.integral_mono_on hAB
          ((hkc.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _) intervalIntegrable_const hpt
      _ = _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        field_simp [hTp.ne']
        ring
  change ‖k T‖+(∫ t : ℝ in T/2..T, ‖deriv k t‖) ≤ (4*(B+D)/|c|)*T^c*G
  calc
    _ ≤ (4*B/|c|)*T^c*G+4*D*T^c*G := add_le_add hEnd hVar
    _ = (4*B/|c|+4*D)*(T^c*G) := by ring
    _ ≤ (4*(B+D)/|c|)*(T^c*G) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      apply (le_div_iff₀ hc).2
      rw [add_mul,div_mul_cancel₀ _ hc.ne']
      nlinarith only [hc',mul_nonneg hD.le (sub_nonneg.mpr hc')]
    _ = _ := by ring

/-- Multiplication by the signed Mellin kernel preserves any uniform
primitive bound, with the same Gaussian height factor as the kernel. -/
theorem norm_integral_xiMellinKernel_mul_le_of_bounded_primitive :
    ∃ C : ℝ, 0 < C ∧ ∀ (T c u K : ℝ), 1 ≤ T → -(1/4 : ℝ) ≤ c → c ≤ 1 → c ≠ 0 →
      ∀ g : ℝ → ℂ, Continuous g →
      (∀ t ∈ Set.Icc (T/2) T, ‖∫ y : ℝ in T/2..t, g y‖ ≤ K) →
      ‖∫ t : ℝ in T/2..T, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*g t‖ ≤
        K*(C/|c|)*T^c*momentGaussian u := by
  obtain ⟨C,hC,hvar⟩ := xiMellinKernel_vertical_variation_bound
  refine ⟨C,hC,?_⟩
  intro T c u K hT hc₁ hc₂ hc₀ g hg hp
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hAB : T/2 ≤ T := by linarith only [hT₀]
  let w := (c : ℂ)+(u : ℂ)*I
  let k := fun t : ℝ => xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) w
  have hwr : w.re = c := by simp [w]
  have hkc : ContDiff ℝ 1 k := xiMellinKernel_critical_contDiff (hwr.symm ▸ hc₁)
  have hn : 0 ≤ K := (norm_nonneg _).trans (hp T ⟨hAB,le_rfl⟩)
  have hh := Density.norm_integral_mul_le_of_bounded_primitive hAB hg hkc hp
  exact hh.trans ((mul_le_mul_of_nonneg_left (hvar T c u hT hc₁ hc₂ hc₀) hn).trans_eq (by ring))

end Legendre.Zeta
