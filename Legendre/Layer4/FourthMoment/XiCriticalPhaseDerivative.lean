/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalReflection
public import Legendre.GammaBounds.GammaNormDerivative
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
namespace Legendre.Zeta

open Complex Set
open scoped ComplexConjugate

/-- The logarithmic derivative of the Gamma reflection phase along the critical line. -/
noncomputable def xiCriticalFrequency (t : ℝ) : ℝ :=
  2*((Complex.digamma (((1/2 : ℂ)+(t : ℂ)*I)/2)).re-Real.log Real.pi)

private theorem gammaReal_critical_hasDerivAt (t : ℝ) :
    let s := (1/2 : ℂ)+(t : ℂ)*I
    HasDerivAt (fun y : ℝ => Gammaℝ ((1/2 : ℂ)+(y : ℂ)*I))
      ((I/2)*(Complex.digamma (s/2)-(Real.log Real.pi : ℂ))*Gammaℝ s) t := by
  dsimp only
  let s := fun y : ℝ => (1/2 : ℂ)+(y : ℂ)*I
  let p := fun y : ℝ => (Real.pi : ℂ)^(-s y/2)
  let g := fun y : ℝ => Gamma (s y/2)
  have hs : HasDerivAt s I t := by
    simpa only [s,id_eq,one_mul,ofReal_one] using
      (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (1/2 : ℂ)
  have hpos : 0 < (s t/2).re := by norm_num [s]
  have hg₀ : Gamma (s t/2) ≠ 0 := Gamma_ne_zero_of_re_pos hpos
  have hdig : deriv Gamma (s t/2) = Complex.digamma (s t/2)*Gamma (s t/2) := by
    rw [digamma_def,logDeriv_apply]
    exact (div_mul_cancel₀ _ hg₀).symm
  have hg : HasDerivAt g ((I/2)*Complex.digamma (s t/2)*g t) t := by
    have h := (Density.GammaBounds.gamma_differentiableAt_pos hpos).hasDerivAt.scomp t (hs.div_const 2)
    convert h using 1
    · rfl
    · dsimp only [g,Function.comp_apply]
      rw [hdig,smul_eq_mul]
      ring
  have hp : HasDerivAt p (-(I/2)*(Real.log Real.pi : ℂ)*p t) t := by
    let L := Complex.log (Real.pi : ℂ)
    have h := (((hs.neg.div_const (2 : ℂ)).const_mul L).cexp)
    have hL : L = (Real.log Real.pi : ℂ) := (Complex.ofReal_log Real.pi_pos.le).symm
    have he : p = fun y : ℝ => Complex.exp (L*(-s y/2)) := by
      funext y
      exact cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) _
    rw [he]
    simp only [Pi.neg_apply] at h
    convert h using 1
    rw [hL]
    ring
  change HasDerivAt (fun y : ℝ => p y*g y)
    ((I/2)*(Complex.digamma (s t/2)-(Real.log Real.pi : ℂ))*(p t*g t)) t
  convert hp.mul hg using 1
  ring

/-- The actual unit Gamma reflection satisfies the phase differential equation. -/
theorem xiCriticalPhase_hasDerivAt (t : ℝ) :
    HasDerivAt xiCriticalPhase (I*(xiCriticalFrequency t : ℂ)*xiCriticalPhase t) t := by
  let g := fun y : ℝ => Gammaℝ ((1/2 : ℂ)+(y : ℂ)*I)
  let z := ((1/2 : ℂ)+(t : ℂ)*I)/2
  let d := (I/2)*(Complex.digamma z-(Real.log Real.pi : ℂ))
  have hg : HasDerivAt g (d*g t) t := gammaReal_critical_hasDerivAt t
  have hG : g t ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hGc : conj (g t) ≠ 0 := fun h => hG (by simpa using congrArg conj h)
  have hcg : HasDerivAt (fun y : ℝ => conj (g y)) (conj d*conj (g t)) t := by
    have h := hg.star
    change HasDerivAt (fun y : ℝ => conj (g y)) (conj (d*g t)) t at h
    rwa [map_mul] at h
  have hdim : d.im = ((Complex.digamma z).re-Real.log Real.pi)/2 := by
    dsimp only [d]
    norm_num [Complex.mul_im,Complex.div_im,Complex.div_re]
    ring
  have hd : 2*(d-conj d) = I*(xiCriticalFrequency t : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp only [Complex.mul_im,Complex.sub_im,Complex.conj_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,Complex.ofReal_re]
      norm_num [hdim,xiCriticalFrequency,z]
  have h := (hg.div hcg hGc).pow 2
  change HasDerivAt (fun y : ℝ => (g y/conj (g y))^2)
    (I*(xiCriticalFrequency t : ℂ)*(g t/conj (g t))^2) t
  convert h using 1
  rw [← hd]
  simp only [Pi.div_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  field_simp [hGc]

private theorem digamma_real_vertical_monotone (a : ℝ) (ha : 0 < a) :
    MonotoneOn (fun t : ℝ => (Complex.digamma ((a : ℂ)+(t : ℂ)*I)).re) (Ici 0) := by
  intro x hx y hy hxy
  let w := fun t : ℝ => (a : ℂ)+(t : ℂ)*I
  have hw (t : ℝ) : 0 < (w t).re := by simpa [w] using ha
  let f := fun t : ℝ => fun n : ℕ => (Density.GammaBounds.densityDigammaTerm (w t) n).re
  have hsum (t : ℝ) : HasSum (f t)
      ((Complex.digamma (w t)).re+Real.eulerMascheroniConstant) := by
    simpa only [add_re,ofReal_re,f] using
      Complex.hasSum_re (Density.GammaBounds.density_digamma_hasSum (w t) (hw t))
  have hterm (t : ℝ) (n : ℕ) :
      f t n = ((n : ℝ)+1)⁻¹-(a+n)/((a+n)^2+t^2) := by
    dsimp only [f,Density.GammaBounds.densityDigammaTerm]
    rw [sub_re]
    have hreal : ((n : ℂ)+1)⁻¹ = ↑(((n : ℝ)+1)⁻¹) := by push_cast; ring
    rw [hreal,ofReal_re,inv_re,Complex.normSq_apply]
    simp [w,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re,← pow_two]
  have hpoint (n : ℕ) : f x n ≤ f y n := by
    rw [hterm,hterm]
    have hr : 0 < a+n := by positivity
    have hx' : 0 ≤ x := hx
    have ht : x^2 ≤ y^2 := pow_le_pow_left₀ hx' hxy 2
    exact sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity)
      (add_le_add_right ht ((a+(n : ℝ))^2))) _
  have h := (hsum x).summable.tsum_le_tsum hpoint (hsum y).summable
  rw [(hsum x).tsum_eq,(hsum y).tsum_eq] at h
  exact le_of_add_le_add_right h

/-- The phase frequency is increasing on the positive critical line. -/
theorem xiCriticalFrequency_monotone : MonotoneOn xiCriticalFrequency (Ici 0) := by
  intro x hx y hy hxy
  have hs (t : ℝ) : ((1/2 : ℂ)+(t : ℂ)*I)/2 = (1/4 : ℂ)+((t/2 : ℝ) : ℂ)*I := by
    push_cast
    ring
  simp only [xiCriticalFrequency,hs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sub_le_sub_right
  have hx' : x/2 ∈ Ici (0 : ℝ) := div_nonneg (show 0 ≤ x from hx) (by norm_num)
  have hy' : y/2 ∈ Ici (0 : ℝ) := div_nonneg (show 0 ≤ y from hy) (by norm_num)
  simpa only [ofReal_div,ofReal_one,ofReal_ofNat] using
    digamma_real_vertical_monotone (1/4) (by norm_num) hx' hy'
      (div_le_div_of_nonneg_right hxy (by norm_num : (0 : ℝ) ≤ 2))

/-- The frequency is continuously differentiable across the full real line. -/
theorem xiCriticalFrequency_contDiff : ContDiff ℝ 1 xiCriticalFrequency := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let w := fun y : ℝ => ((1/2 : ℂ)+(y : ℂ)*I)/2
  have hp : 0 < (w t).re := by norm_num [w]
  have ha : AnalyticAt ℂ Gamma (w t) := by
    have h : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} :=
      fun z hz => (Density.GammaBounds.gamma_differentiableAt_pos hz).differentiableWithinAt
    exact h.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ hp
  have hd : AnalyticAt ℂ Complex.digamma (w t) := by
    simpa only [digamma_def,logDeriv] using ha.deriv.div ha (Gamma_ne_zero_of_re_pos hp)
  have hw : ContDiff ℝ 1 w := by
    have ho : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    dsimp only [w]
    exact (contDiff_const.add (ho.mul contDiff_const)).div_const 2
  have hs : ContDiffAt ℝ 1 (fun x : ℝ => Complex.digamma (w x)) t :=
    (hd.contDiffAt.restrict_scalars ℝ).comp t hw.contDiffAt
  exact contDiffAt_const.mul ((Complex.reCLM.contDiff.contDiffAt.comp t hs).sub contDiffAt_const)

/-- The phase slope has the correct double logarithmic height term. -/
theorem xiCriticalFrequency_lower (t : ℝ) (ht : 0 ≤ t) :
    2*Real.log (t/2+2)-2*(59+|Real.eulerMascheroniConstant|+Real.log Real.pi) ≤
      xiCriticalFrequency t := by
  let z := ((1/2 : ℂ)+(t : ℂ)*I)/2
  have hz : z.re = 1/4 := by norm_num [z]
  have hi : z.im = t/2 := by norm_num [z]
  have h := Density.GammaBounds.sharp_digamma_strip z (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  have hb := (Complex.abs_re_le_norm
    (Complex.digamma z - (Real.log (|z.im|+2) : ℂ))).trans h
  rw [sub_re,ofReal_re,hi,abs_of_nonneg (div_nonneg ht (by norm_num))] at hb
  have hL := (abs_le.mp hb).1
  change _ ≤ 2*((Complex.digamma z).re-Real.log Real.pi)
  linarith only [hL]

end Legendre.Zeta
