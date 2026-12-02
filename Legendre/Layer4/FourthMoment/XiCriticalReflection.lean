/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.XiMellinKernel

@[expose] public section
namespace Legendre.Zeta

open Complex
open scoped ComplexConjugate

/-- The unit complex factor in the reflected half of the critical-line square. -/
noncomputable def xiCriticalPhase (t : ℝ) : ℂ :=
  let s := (1/2 : ℂ)+(t : ℂ)*I
  (Gammaℝ s/conj (Gammaℝ s))^2

theorem norm_xiCriticalPhase (t : ℝ) : ‖xiCriticalPhase t‖ = 1 := by
  let s := (1/2 : ℂ)+(t : ℂ)*I
  have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num [s])
  change ‖(Gammaℝ s/conj (Gammaℝ s))^2‖ = 1
  rw [norm_pow,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr hg),one_pow]

private theorem xiSquareNormalizer_ratio (t : ℝ) :
    let s := (1/2 : ℂ)+(t : ℂ)*I
    xiSquareNormalizer s/conj (xiSquareNormalizer s) = xiCriticalPhase t := by
  dsimp only
  let s := (1/2 : ℂ)+(t : ℂ)*I
  have hs : s.re = 1/2 := by norm_num [s]
  have hr : (1 : ℂ)-s = conj s := by
    apply Complex.ext
    · norm_num [hs]
    · simp
  have hpoly : conj (s*(s-1)) = s*(s-1) := by
    rw [map_mul,map_sub,map_one,← hr]
    ring
  have hQ : s*(s-1) ≠ 0 := by
    have hq := xiSquareNormalizer_ne_zero hs
    intro he
    apply hq
    simp [xiSquareNormalizer,he]
  change xiSquareNormalizer s/conj (xiSquareNormalizer s) = _
  rw [xiSquareNormalizer,map_pow,map_mul,hpoly,← div_pow]
  congr 1
  exact mul_div_mul_left _ _ hQ

/-- The normalized xi contours make up the actual critical-line zeta square
with a unit Gamma reflection factor. -/
theorem riemannZeta_critical_square_eq_smoothed_reflection (t : ℝ) :
    let s := (1/2 : ℂ)+(t : ℂ)*I
    riemannZeta s^2 = xiSmoothedZetaSquare s+
      conj (xiCriticalPhase t)*conj (xiSmoothedZetaSquare s) := by
  dsimp only
  let s := (1/2 : ℂ)+(t : ℂ)*I
  have hs : s.re = 1/2 := by norm_num [s]
  have hQ := xiSquareNormalizer_ne_zero hs
  have hspos : 0 < s.re := by rw [hs]; norm_num
  have hs1 : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    rw [hs,one_re] at hh
    norm_num at hh
  have hnum : zetaXi s^2 = xiSquareNormalizer s*riemannZeta s^2 := by
    rw [zetaXi_eq_gamma_zeta hspos hs1]
    unfold xiSquareNormalizer
    ring
  have hreflect : (1 : ℂ)-s = conj s := by
    apply Complex.ext
    · norm_num [hs]
    · simp
  have he := congrArg (fun v : ℂ => v/xiSquareNormalizer s) (zetaXi_square_equation s hs)
  rw [hnum,mul_div_cancel_left₀ _ hQ,add_div,hreflect,xiSquareIntegral_conj] at he
  change riemannZeta s^2 = _
  rw [he]
  refine congrArg ((xiSquareIntegral s/xiSquareNormalizer s)+·) ?_
  have hp := xiSquareNormalizer_ratio t
  change xiSquareNormalizer s/conj (xiSquareNormalizer s) = xiCriticalPhase t at hp
  change conj (xiSquareIntegral s)/xiSquareNormalizer s =
    conj (xiCriticalPhase t)*conj (xiSquareIntegral s/xiSquareNormalizer s)
  rw [← hp,map_div₀,map_div₀,conj_conj]
  have hh : conj (xiSquareNormalizer s) ≠ 0 := fun h => hQ (by simpa using congrArg conj h)
  field_simp [hQ,hh]

/-- Expanding the two reflected terms preserves their interference term. -/
theorem norm_square_add_phase_conj (a u : ℂ) (hu : ‖u‖ = 1) :
    ‖a+conj u*conj a‖^2 = 2*‖a‖^2+2*(u*a^2).re := by
  have hmul : ‖conj u*conj a‖^2 = ‖a‖^2 := by rw [norm_mul,norm_conj,norm_conj,hu,one_mul]
  rw [norm_add_sq_real,hmul]
  have he : inner ℝ a (conj u*conj a) = (u*a^2).re := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    change (conj u*conj a*conj a).re = _
    rw [← Complex.conj_re (u*a^2),map_mul,map_pow,pow_two,mul_assoc]
  rw [he]
  ring

end Legendre.Zeta
