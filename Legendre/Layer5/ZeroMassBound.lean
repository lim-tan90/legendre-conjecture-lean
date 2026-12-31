/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.DensitySummation
public import Legendre.Layer5.HybridDensity

/-! # Global density bounds for the short-interval zero contribution -/
@[expose] public section
namespace Legendre.Zeta
open Set

/-- Extend the hybrid estimate down to σ = 0 using
the total zero count. The coefficient also absorbs all possible real zeros. -/
theorem symmetricCountMajorant_density {b : ℝ} (hb : 30/13 < b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ T : ℝ, 7 ≤ T → ∀ σ : ℝ, σ ≤ 1 →
      symmetricCountMajorant σ T ≤ K * T^(b*(1-σ)) * (1+Real.log T)^38 := by
  obtain ⟨C,hC,hc⟩ := hybrid_density_log_bound hb
  let R := ∑ s ∈ (symmetricZeros_finite 0).toFinset, (zeroMultiplicity s : ℝ)
  have hr : 0 ≤ R := by unfold R; positivity
  have hg := globalZeroCountConstant_pos
  refine ⟨1+R+2*(C+globalZeroCountConstant),by linarith,fun T hT σ hσ => ?_⟩
  have ht : 1 ≤ T := by linarith
  let X := T^(b*(1-σ))
  let L := (1+Real.log T)^38
  have hx : 1 ≤ X := Real.one_le_rpow ht (mul_nonneg (by linarith) (sub_nonneg.mpr hσ))
  have hl : 1 ≤ 1+Real.log T := le_add_of_nonneg_right (Real.log_nonneg ht)
  have hl' : 1 ≤ L := one_le_pow₀ hl
  have hxl : 1 ≤ X * L := one_le_mul_of_one_le_of_one_le hx hl'
  have hN : (zeroDensityCount σ T : ℝ) ≤ (C+globalZeroCountConstant)*X*L := by
    rcases le_total (1/2 : ℝ) σ with hs | hs
    · refine (hc σ ⟨hs,hσ⟩ T (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ X)) (by linarith : 0 ≤ L)
    · have htx : T ≤ X := Real.self_le_rpow_of_one_le ht (by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hs)])
      have hlog : Real.log T ≤ L :=
        le_trans (by linarith : Real.log T ≤ 1+Real.log T) (le_self_pow₀ hl (by norm_num))
      refine (zeroDensityCount_le_mul_log σ hT).trans ?_
      exact mul_le_mul (mul_le_mul (by linarith) htx (by linarith) (by linarith)) hlog
        (Real.log_nonneg ht) (mul_nonneg (by linarith) (by linarith))
  have hR := le_mul_of_one_le_right (by linarith : 0 ≤ 1+R) hxl
  change 1 + (2*(zeroDensityCount σ T : ℝ) + R) ≤ (1+R+2*(C+globalZeroCountConstant))*X*L
  linarith only [hR,hN]

/-- A zero-free width η at the selected height gives a bound uniform in x.
The absolute coefficient is chosen before the height and the width. -/
theorem intervalZeroMass_le_hybrid {b : ℝ} (hb₀ : 30/13 < b) (hbu : b ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 7 ≤ T → ∀ x : ℝ, T^b ≤ x →
      ∀ η : ℝ, (∀ s ∈ symmetricZeros T, s.re ≤ 1-η) →
      intervalZeroMass x T ≤ C * (1+Real.log T)^39 * (T^b/x)^η := by
  obtain ⟨K,hK,hk⟩ := symmetricCountMajorant_density hb₀
  have hkp : 0 < K := by linarith
  refine ⟨K*(K+41),by positivity,fun T hT x hx η hη => ?_⟩
  have ht : 0 < T := by linarith
  have hxp : 0 < x := (Real.rpow_pos_of_pos ht _).trans_le hx
  have hl := Real.log_nonneg (show 1 ≤ T by linarith)
  have hL : 0 < 1+Real.log T := by linarith
  have hlog : Real.log (symmetricCountMajorant 0 T) ≤ (K+41)*(1+Real.log T) := by
    have hm : 0 < symmetricCountMajorant 0 T := by unfold symmetricCountMajorant; positivity
    have h := Real.log_le_log hm (hk T hT 0 (by norm_num))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hkp.ne' (by positivity),
      Real.log_rpow ht,Real.log_pow] at h
    norm_num at h
    nlinarith [mul_le_mul_of_nonneg_right hbu hl, Real.log_le_sub_one_of_pos hkp, Real.log_le_sub_one_of_pos hL]
  let B := K * (1+Real.log T)^38 * (T^b/x)^η
  have hb : 0 ≤ B := by unfold B; positivity
  refine (intervalZeroMass_le_of_density hxp hb ?_).trans
    ((mul_le_mul_of_nonneg_left hlog hb).trans_eq ?_)
  · intro s hs
    have hq := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < T^b/x)
      ((div_le_one hxp).mpr hx) (show η ≤ 1-s.re by linarith [hη s hs])
    calc
      _ ≤ x^(s.re-1) * (K * T^(b*(1-s.re)) * (1+Real.log T)^38) :=
        mul_le_mul_of_nonneg_left (hk T hT s.re hs.1.2.2.le) (by positivity)
      _ = K * (1+Real.log T)^38 * (T^b/x)^(1-s.re) := by
        rw [Real.div_rpow (by positivity) hxp.le, ← Real.rpow_mul ht.le,
          show s.re-1 = -(1-s.re) by ring, Real.rpow_neg hxp.le]
        ring
      _ ≤ B := mul_le_mul_of_nonneg_left hq (by positivity)
  · unfold B
    rw [pow_succ (1+Real.log T) 38]
    ac_rfl

/-- Specialization to the classical zero-density exponent. -/
theorem intervalZeroMass_le_twelve_fifths :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 7 ≤ T → ∀ x : ℝ, T^(12/5 : ℝ) ≤ x →
      ∀ η : ℝ, (∀ s ∈ symmetricZeros T, s.re ≤ 1-η) →
      intervalZeroMass x T ≤ C * (1+Real.log T)^39 * (T^(12/5 : ℝ)/x)^η := by
  exact intervalZeroMass_le_hybrid (by norm_num) (by norm_num)

end Legendre.Zeta
