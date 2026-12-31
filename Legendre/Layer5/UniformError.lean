/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer5.IntegerPerron

/-! # A common Perron error bound for integer endpoints -/
@[expose] public section
namespace Legendre.Zeta

/-- Fixing σ just above one makes the tail coefficient independent of m. -/
theorem perronErrorUpper_integer_uniform {σ : ℝ} (hs : 1 < σ) (hu : σ ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 1 ≤ m →
      perronErrorUpper m σ ≤ D * (m : ℝ)^σ * (1+Real.log (2*m : ℕ))^2 := by
  let A := 2 / (Real.pi * Real.log 2) * ((2 / (σ - 1)) * (1 + 2 / (σ - 1)))
  have hp : 0 < σ - 1 := by linarith
  have ha : 0 < A := by unfold A; positivity
  refine ⟨6 / Real.pi + A,by positivity,fun m hm => ?_⟩
  let L := Real.log (2*m : ℕ)
  have hl : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*m by omega))
  have hl' : 1 ≤ (1+L)^2 := one_le_pow₀ (by linarith)
  refine (perronErrorUpper_integer_le hm hs hu).trans ?_
  have h₁ : L * (2 * (m : ℝ)^σ / Real.pi) * (3*(1+L)) ≤
      (1+L) * (2 * (m : ℝ)^σ / Real.pi) * (3*(1+L)) := by
    gcongr
    linarith
  have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ A * (m : ℝ)^σ) hl'
  refine (add_le_add h₁ (le_trans ?_ h₂)).trans_eq ?_
  · unfold A
    exact le_of_eq (by ring)
  · unfold L
    ring

/-- Uniform in every endpoint m between T and M. -/
theorem intervalPerronError_uniform {σ C : ℝ} (hs : 1 < σ) (hu : σ ≤ 2) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ H T M : ℝ, 7 ≤ H → H ≤ T → H+6 ≤ 2*M →
      ∀ m : ℕ, T ≤ m → (m : ℝ) ≤ M →
      intervalPerronError C H T σ m ≤ D * M^σ * (1+Real.log (2*M))^2 / T := by
  obtain ⟨D,hd,hb⟩ := perronErrorUpper_integer_uniform hs hu
  refine ⟨D+4*C,by positivity,fun H T M hH ht hHM m hm hmM => ?_⟩
  have ht' : 0 < T := by linarith
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hm' : 0 < (m : ℝ) := by linarith
  have hM : 0 < M := by linarith
  have hσ : 0 < σ := by linarith
  have hpow := Real.rpow_le_rpow hm'.le hmM hσ.le
  have hmp := Real.self_le_rpow_of_one_le hm1 hs.le
  have hn : (m : ℝ)^(-(1/8 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num)
  have hneg : (m : ℝ)^(-(1/8 : ℝ)) ≤ M^σ/T :=
    hn.trans ((one_le_div ht').mpr (hm.trans (hmp.trans hpow)))
  have hlog := Real.log_nonneg (by linarith : 1 ≤ 2*(m : ℝ))
  have hlogH := Real.log_nonneg (by linarith : 1 ≤ H+6)
  have hlogM := Real.log_nonneg (by linarith : 1 ≤ 2*M)
  have hleft : perronErrorUpper m σ / T ≤ D * M^σ * (1+Real.log (2*M))^2 / T := by
    refine div_le_div_of_nonneg_right ((hb m (by exact_mod_cast hm1)).trans ?_) ht'.le
    push_cast
    gcongr
  have hright : (m : ℝ)^(-(1/8 : ℝ)) +
      (σ+1/8)*max ((m : ℝ)^(-(1/8 : ℝ))) ((m : ℝ)^σ)/T ≤ 4*M^σ/T := by
    rw [max_eq_right (by linarith)]
    have h3 : (σ+1/8)*(m : ℝ)^σ/T ≤ 3*M^σ/T := by
      gcongr
      linarith
    exact (add_le_add hneg h3).trans_eq (by ring)
  have hl : (Real.log (H+6))^2 ≤ (1+Real.log (2*M))^2 := by
    have h := Real.log_le_log (by linarith : 0 < H+6) hHM
    gcongr
    linarith
  unfold intervalPerronError
  refine (add_le_add hleft (mul_le_mul (mul_le_mul_of_nonneg_left hl hc.le) hright
    (by positivity) (by positivity))).trans_eq ?_
  ring

end Legendre.Zeta
