/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.GammaBounds.GammaNormDerivative
public import Legendre.GammaBounds.GaussianWeight

@[expose] public section
namespace Legendre.Density.GammaBounds

open Complex

/-- The derivative of the real Gamma factor along a vertical line. -/
theorem gammaReal_vertical_hasDerivAt {a : ℂ} (ha : 0 < a.re) (t : ℝ) :
    let s := a+(t : ℂ)*I
    HasDerivAt (fun y : ℝ => Gammaℝ (a+(y : ℂ)*I))
      ((I/2)*(Complex.digamma (s/2)-(Real.log Real.pi : ℂ))*Gammaℝ s) t := by
  dsimp only
  let s := fun y : ℝ => a+(y : ℂ)*I
  let p := fun y : ℝ => (Real.pi : ℂ)^(-s y/2)
  let g := fun y : ℝ => Gamma (s y/2)
  have hs : HasDerivAt s I t := by
    simpa only [s,id_eq,one_mul,ofReal_one] using
      (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add a
  have hpos : 0 < (s t/2).re := by norm_num [s]; linarith only [ha]
  have hg₀ : Gamma (s t/2) ≠ 0 := Gamma_ne_zero_of_re_pos hpos
  have hdig : deriv Gamma (s t/2) = Complex.digamma (s t/2)*Gamma (s t/2) := by
    rw [digamma_def,logDeriv_apply]
    exact (div_mul_cancel₀ _ hg₀).symm
  have hg : HasDerivAt g ((I/2)*Complex.digamma (s t/2)*g t) t := by
    have h := (gamma_differentiableAt_pos hpos).hasDerivAt.scomp t (hs.div_const 2)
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

/-- Taking the quotient cancels the logarithmic derivative of the power of pi. -/
theorem gammaSquareGaussianWeight_vertical_hasDerivAt {a w : ℂ}
    (ha : 0 < a.re) (haw : 0 < (a+w).re) (t : ℝ) :
    let s := a+(t : ℂ)*I
    HasDerivAt (fun y : ℝ => gammaSquareGaussianWeight (a+(y : ℂ)*I) w)
      (I*(Complex.digamma ((s+w)/2)-Complex.digamma (s/2))*gammaSquareGaussianWeight s w) t := by
  dsimp only
  let s := fun y : ℝ => a+(y : ℂ)*I
  let d := fun z : ℂ => (I/2)*(Complex.digamma (z/2)-(Real.log Real.pi : ℂ))
  have h₀ : HasDerivAt (fun y : ℝ => Gammaℝ (s y)) (d (s t)*Gammaℝ (s t)) t :=
    gammaReal_vertical_hasDerivAt ha t
  have h₁ : HasDerivAt (fun y : ℝ => Gammaℝ (s y+w)) (d (s t+w)*Gammaℝ (s t+w)) t := by
    have he (y : ℝ) : a+w+(y : ℂ)*I = s y+w := by dsimp [s]; ring
    simpa only [he] using gammaReal_vertical_hasDerivAt haw t
  have hn : Gammaℝ (s t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa [s] using ha)
  have hq := ((h₁.div h₀ hn).pow 2).mul_const (Complex.exp (w^2))
  change HasDerivAt (fun y => (Gammaℝ (s y+w)/Gammaℝ (s y))^2*Complex.exp (w^2))
    (I*(Complex.digamma ((s t+w)/2)-Complex.digamma (s t/2))*
      ((Gammaℝ (s t+w)/Gammaℝ (s t))^2*Complex.exp (w^2))) t
  convert hq using 1
  dsimp [d]
  field_simp [hn]
  ring

end Legendre.Density.GammaBounds
