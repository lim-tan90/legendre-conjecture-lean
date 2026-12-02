/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.GaussianContourShift

@[expose] public section
namespace Legendre.Zeta

open Complex Filter MeasureTheory Set
open scoped Topology

/-- A Gaussian strip shift across zero recovers the numerator's value at zero. -/
theorem gaussian_strip_vertical_sub_residue (F : ℂ → ℂ) (a b K : ℝ) (ha : a < 0) (hb : 0 < b)
    (hF : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ F z)
    (hbound : ∀ x ∈ Icc a b, ∀ u : ℝ,
      ‖F ((x : ℂ)+u*I)‖ ≤ K*Real.exp (-(u^2)/4)) :
    (∫ u : ℝ, F ((b : ℂ)+u*I)/((b : ℂ)+u*I))-
      (∫ u : ℝ, F ((a : ℂ)+u*I)/((a : ℂ)+u*I)) =
        (2*(Real.pi : ℂ))*F 0 := by
  let f := fun w => F w/w
  have hab := ha.le.trans hb.le
  have hVert (x : ℝ) (hx : x ∈ Icc a b) (hx₀ : x ≠ 0) :
      Integrable (fun u : ℝ => f ((x : ℂ)+u*I)) := by
    have hc : Continuous (fun u : ℝ => f ((x : ℂ)+u*I)) := by
      apply continuous_iff_continuousAt.mpr
      intro u
      have hn : ((x : ℂ)+u*I) ≠ 0 := fun h => hx₀ (by simpa using congrArg Complex.re h)
      have h : AnalyticAt ℂ f ((x : ℂ)+u*I) :=
        (hF _ (by simpa using hx.1) (by simpa using hx.2)).div analyticAt_id hn
      exact h.continuousAt.comp (f := fun u : ℝ => (x : ℂ)+u*I) (by fun_prop)
    have hi : Integrable (fun u : ℝ => Real.exp (-(u^2)/4)) := by
      convert integrable_exp_neg_mul_sq (b := (1/4 : ℝ)) (by norm_num) using 1
      funext u
      congr 1
      ring
    apply (hi.const_mul (K/|x|)).mono' hc.aestronglyMeasurable
    filter_upwards with u
    have hn : |x| ≤ ‖(x : ℂ)+u*I‖ := by
      simpa using abs_re_le_norm ((x : ℂ)+u*I)
    dsimp only [f]
    rw [norm_div]
    calc
      _ ≤ ‖F ((x : ℂ)+u*I)‖/|x| :=
        div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hx₀) hn
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (hbound x hx u) (abs_nonneg x)
        simpa only [div_mul_eq_mul_div] using h
  have hHorizontal (x : ℝ) (hx : x ∈ Icc a b) (u : ℝ) (hu : 1 ≤ |u|) :
      ‖f ((x : ℂ)+u*I)‖ ≤ K*Real.exp (-(u^2)/4) := by
    have hn : 1 ≤ ‖(x : ℂ)+u*I‖ := hu.trans (by simpa using abs_im_le_norm ((x : ℂ)+u*I))
    simpa only [f,norm_div] using (div_le_self (norm_nonneg _) hn).trans (hbound x hx u)
  have hl := gaussian_strip_rectangle_limit f a b K hab
    (hVert a ⟨le_rfl,hab⟩ ha.ne) (hVert b ⟨hab,le_rfl⟩ hb.ne') hHorizontal
  have hrec (R : ℝ) (hR : 1 ≤ R) :
      xiRectangleIntegral f a b (-R) R = (2*(Real.pi : ℂ)*I)*F 0 := by
    let z := (a : ℂ)+(-R : ℝ)*I
    let w := (b : ℂ)+(R : ℂ)*I
    have hR₀ : 0 < R := by linarith only [hR]
    have hzwre : z.re ≤ w.re := by simpa [z,w] using hab
    have hzwim : z.im ≤ w.im := by simp [z,w]; linarith only [hR]
    have hmid : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
      rw [rectangle_mem_nhds_iff,mem_reProdIm]
      have hz : z.re = a ∧ z.im = -R := by simp [z]
      have hw : w.re = b ∧ w.im = R := by simp [w]
      rw [hz.1,hw.1,hz.2,hw.2,uIoo_of_le hab,uIoo_of_le (show -R ≤ R by linarith only [hR])]
      simp only [zero_re,zero_im]
      exact ⟨⟨ha,hb⟩,by linarith only [hR],hR₀⟩
    have hDiff : DifferentiableOn ℂ F (Rectangle z w) := by
      intro v hv
      have hre : v.re ∈ Icc a b := by
        have hh := (Complex.mem_reProdIm.1 hv).1
        simpa [z,w,uIcc_of_le hab] using hh
      exact (hF v hre.1 hre.2).differentiableAt.differentiableWithinAt
    have hd := (Complex.differentiableOn_dslope (f := F) (s := Rectangle z w) (c := 0) hmid).2 hDiff
    have he : EqOn (f-fun v => F 0/(v-0)) (dslope F 0) (Rectangle z w \ {0}) := by
      intro v hv
      rw [dslope_of_ne F hv.2]
      simp only [f,Pi.sub_apply,slope,smul_eq_mul,vsub_eq_sub,sub_zero]
      ring
    have h := ResidueTheoremOnRectangleWithSimplePole hzwre hzwim hmid hd he
    change (1/(2*(Real.pi : ℂ)*I))*xiRectangleIntegral f a b (-R) R = F 0 at h
    have hpi : (2*(Real.pi : ℂ)*I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
    calc
      _ = (2*(Real.pi : ℂ)*I)*((1/(2*(Real.pi : ℂ)*I))*xiRectangleIntegral f a b (-R) R) := by
        field_simp
      _ = _ := by rw [h]
  have he := tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact (hrec R hR).symm))
  change (∫ u : ℝ, f ((b : ℂ)+u*I))-(∫ u : ℝ, f ((a : ℂ)+u*I)) = _
  apply mul_left_cancel₀ I_ne_zero
  rw [mul_sub,he]
  ring

end Legendre.Zeta
