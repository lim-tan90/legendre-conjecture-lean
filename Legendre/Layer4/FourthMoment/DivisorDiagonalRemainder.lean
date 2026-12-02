/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiFourthMomentApproximationLimit

@[expose] public section
namespace Legendre.Zeta

open Density Density.Moment

/-- Comparing two nonnegative logarithms costs three powers of an upper bound. -/
theorem abs_fourth_pow_sub_le {x y R D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxR : x ≤ R) (hyR : y ≤ R) (hD : |x-y| ≤ D) :
    |x^4-y^4| ≤ 4*D*R^3 := by
  have hR : 0 ≤ R := hx.trans hxR
  let F := x^3+x^2*y+x*y^2+y^3
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hp : F ≤ 4*R^3 := by
    calc
      _ ≤ R^3+R^2*R+R*R^2+R^3 := by dsimp [F]; gcongr
      _ = _ := by ring
  rw [show x^4-y^4 = (x-y)*F by dsimp [F]; ring,abs_mul,abs_of_nonneg hF]
  exact (mul_le_mul hD hp hF ((abs_nonneg _).trans hD)).trans_eq (by ring)

/-- If a cutoff logarithm differs by a fixed amount from the logarithm
of the height, the divisor-square diagonal retains a cubic-log error. -/
theorem exists_xiCriticalEnergy_height_remainder (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ M → 1 ≤ T →
      |Real.log M-Real.log T| ≤ D →
      |xiCriticalEnergy (Finset.Icc 1 M)-(Real.log T)^4/(4*Real.pi^2)| ≤
        C*(1+Real.log T)^3 := by
  obtain ⟨B,hB,hDiagonal⟩ := abs_harmonicDivisorSquare_sub_log_main_le
  let a := (4*Real.pi^2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨(B+4*D*a)*(1+D)^3,by positivity,?_⟩
  intro M T hM hT hclose
  let x := Real.log M
  let y := Real.log T
  let R := (1+D)*(1+y)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast hM)
  have hy : 0 ≤ y := Real.log_nonneg hT
  have hr : 1+y+D ≤ R := by dsimp only [R]; nlinarith only [mul_nonneg hD hy]
  have hLR : 1+x ≤ R := by
    have h := (abs_le.mp hclose).2
    change x-y ≤ D at h
    linarith only [h,hr]
  have hxR : x ≤ R := by linarith only [hLR]
  have hyR : y ≤ R := by linarith only [hr,hD]
  have hpow := abs_fourth_pow_sub_le hx hy hxR hyR hclose
  have hm := hDiagonal M (by exact_mod_cast hM)
  rw [← xiCriticalEnergy_Icc] at hm
  change |xiCriticalEnergy (Finset.Icc 1 M)-x^4/(4*Real.pi^2)| ≤ B*(1+x)^3 at hm
  rw [show x^4/(4*Real.pi^2) = a*x^4 by dsimp only [a]; ring] at hm
  change |xiCriticalEnergy (Finset.Icc 1 M)-y^4/(4*Real.pi^2)| ≤ _
  rw [show y^4/(4*Real.pi^2) = a*y^4 by dsimp only [a]; ring]
  have he : xiCriticalEnergy (Finset.Icc 1 M)-a*y^4 =
      (xiCriticalEnergy (Finset.Icc 1 M)-a*x^4)+a*(x^4-y^4) := by ring
  rw [he]
  have hb := hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [hx]) hLR 3) hB.le)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos ha]
  apply (add_le_add hb (mul_le_mul_of_nonneg_left hpow ha.le)).trans_eq
  dsimp only [R,y]
  ring

end Legendre.Zeta
