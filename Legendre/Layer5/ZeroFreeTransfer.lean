/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.ZeroMassBound

/-! # A sufficient zero-free region for power-length intervals -/
@[expose] public section
namespace Legendre.Zeta
open Filter Set

/-- The logarithmic width from Layer 3 only supplies a constant on the
left after multiplication by log T. VinogradovKorobov proves this stronger input. -/
def LogLogZeroFree : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ T : ℝ in atTop, ∀ s ∈ symmetricZeros T,
    A * Real.log (1 + Real.log T) ≤ (1 - s.re) * Real.log T

/-- Each fixed power margin δ permits a fixed multiple of log log T in the
zero-free hypothesis. The bound is uniform over all larger endpoints x. -/
theorem eventually_intervalZeroMass_small (hz : LogLogZeroFree) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, T^(30/13 + δ) ≤ x → intervalZeroMass x T ≤ 1/4 := by
  let b := 30/13 + δ/2
  obtain ⟨C,hC,hb⟩ := intervalZeroMass_le_hybrid (b := b) (by unfold b; linarith) (by unfold b; linarith)
  filter_upwards [hz (80/δ) (by positivity), eventually_ge_atTop (7 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*C))] with T hs ht hL
  intro x hx
  have ht' : 0 < T := by linarith
  have hp : 0 < Real.log T := Real.log_pos (by linarith)
  let L := 1 + Real.log T
  have hl : 1 ≤ L := le_add_of_nonneg_right hp.le
  have hlp : 0 < L := by linarith
  let η := 80/δ * Real.log L / Real.log T
  have he : 0 ≤ η := div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hl)) hp.le
  have hr : ∀ s ∈ symmetricZeros T, s.re ≤ 1-η := by
    intro s h
    have h' : η ≤ 1-s.re := (div_le_iff₀ hp).mpr (hs s h)
    linarith
  have hx' := Real.rpow_pos_of_pos ht' (30/13 + δ)
  have hxt : T^b ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T) (by unfold b; linarith : b ≤ 30/13+δ)).trans hx
  have hrpow : (T^b/x)^η ≤ (L^40)⁻¹ := by
    calc
      _ ≤ (T^b/T^(30/13+δ))^η :=
        Real.rpow_le_rpow (by have := hx'.trans_le hx; positivity)
          (div_le_div_of_nonneg_left (by positivity) hx' hx) he
      _ = (L^40)⁻¹ := by
        rw [← Real.rpow_sub ht', ← Real.rpow_mul ht'.le, Real.rpow_def_of_pos ht']
        have heq : Real.log T * ((b-(30/13+δ))*η) = -(40 * Real.log L) := by
          unfold η b
          field_simp
          ring
        rw [heq, Real.exp_neg, show (40:ℝ) * Real.log L = Real.log (L^40) by
          rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  refine (hb T ht x hxt η hr).trans ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans ?_)
  change C * L^39 * (L^40)⁻¹ ≤ 1/4
  have h4 : 4*C ≤ L := by unfold L; linarith
  calc
    _ = C / L := by field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ hlp (by norm_num : (0:ℝ)<4)]; linarith

end Legendre.Zeta
