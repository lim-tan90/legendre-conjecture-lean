/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.ZeroFreeTransfer
public import Sidon.NumberTheory.ZetaZeroFree

/-!
# From the Vinogradov–Korobov region to the two-sided zero set

The pinned Sidon dependency supplies the positive-height Vinogradov–Korobov
region using David Sanftenberg's RiemannGaussian. See README.md, sources 6–7.
Here the real-axis case uses compact finiteness independently of that input.
-/
@[expose] public section
namespace Legendre.Zeta
open Filter Set Complex
open scoped ComplexConjugate Topology

theorem logLogZeroFree_of_upper_width {w : ℝ → ℝ} {T₀ : ℝ}
    (hu : Sidon.ZetaZeroFreeWidth w T₀) (hw : Tendsto w atTop (𝓝 0))
    (hr : ∀ B : ℝ, ∀ᶠ T : ℝ in atTop,
      B * Real.log (Real.log T) ≤ w T * Real.log T) : LogLogZeroFree := by
  intro A hA
  have hreal : ∀ᶠ T : ℝ in atTop, ∀ s ∈ (symmetricZeros_finite 0).toFinset,
      w T < 1-s.re := by
    apply (eventually_all_finset _).mpr
    intro s hs
    exact hw.eventually_lt_const (sub_pos.mpr
      ((symmetricZeros_finite 0).mem_toFinset.mp hs).1.2.2)
  filter_upwards [hreal, hr (2*A), eventually_ge_atTop T₀,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with T h₀ hres hT hlog
  intro s hs
  have hp (z : ℂ) (hz : z ∈ symmetricZeros T) (hi : 0 < z.im) : z.re ≤ 1 - w T := by
    have hmem := Sidon.mem_criticalZetaZeros.mpr
      ⟨hz.1.1,hz.1.2.1.le,hz.1.2.2.le,hi,(le_abs_self _).trans hz.2⟩
    exact hu T hT (z,0) (Sidon.mem_zetaZeroOccurrences.mpr
      ⟨hmem,Sidon.zeta_zero_multiplicity_pos hz.1.1⟩)
  have hwidth : w T ≤ 1-s.re := by
    rcases lt_trichotomy 0 s.im with h | h | h
    · linarith [hp s hs h]
    · exact (h₀ s ((symmetricZeros_finite 0).mem_toFinset.mpr
        ⟨hs.1,by rw [← h,abs_zero]⟩)).le
    · have hc : conj s ∈ symmetricZeros T :=
        ⟨⟨by rw [riemannZeta_conj,hs.1.1,map_zero],hs.1.2⟩,by simpa using hs.2⟩
      have hh := hp (conj s) hc (by simpa using h)
      rw [conj_re] at hh
      linarith
  have hlog' : Real.log (1+Real.log T) ≤ 2*Real.log (Real.log T) := by
    have he := Real.log_le_log (by linarith : 0 < 1+Real.log T)
      (show 1+Real.log T ≤ (Real.log T)^2 by nlinarith)
    simpa only [Real.log_pow,Nat.cast_ofNat] using he
  exact (mul_le_mul_of_nonneg_left hlog' hA.le).trans
    ((by linarith only [hres] : A*(2*Real.log (Real.log T)) ≤ w T * Real.log T).trans
      (mul_le_mul_of_nonneg_right hwidth (by linarith)))

theorem logLogZeroFree : LogLogZeroFree := by
  obtain ⟨T₀,hT⟩ := Sidon.exists_logarithmicZetaZeroFreeWidth
  apply logLogZeroFree_of_upper_width hT (Sidon.tendsto_logarithmicZeroFreeWidth_zero _)
  intro B
  simpa only [one_mul] using Sidon.eventually_logarithmic_width_reserve
    (by norm_num : (0:ℝ) < 1/20000) zero_lt_one B

end Legendre.Zeta
