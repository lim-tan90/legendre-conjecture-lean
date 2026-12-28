/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Restrict the full Huxley bounds to the original interval ending at 5/6.
-/
module
public import Legendre.Layer4.HuxleyFullDensity

@[expose] public section
namespace Legendre.Density.Moment
open Complex Set
open scoped BigOperators

theorem huxley_curved_exponent_bounds (σ : ℝ) (hσ : 3/4 ≤ σ) (hσu : σ ≤ 5/6) :
    0 ≤ huxleyCurvedExponent σ ∧ huxleyCurvedExponent σ ≤ 1 := by
  exact huxley_full_curved_exponent_bounds σ hσ (by linarith)

/-- A full high-height cover retains a single logarithmic loss. -/
theorem huxley_curved_separated_high_density (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 128 ≤ T → 3/4 ≤ σ → σ ≤ 5/6 →
      ∀ {ι : Type*} (S : Finset ι) (t β : ι → ℝ),
      (∀ i ∈ S, 64 < |t i| ∧ |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
      (∀ i ∈ S, σ ≤ β i ∧ β i ≤ 1 ∧ riemannZeta ((β i : ℂ)+(t i : ℂ)*I) = 0) →
      (S.card : ℝ) ≤ C*T^(huxleyCurvedExponent σ+ε)*(1+Real.log T) := by
  obtain ⟨C,hC,h⟩ := huxley_full_separated_high_density ε hε
  exact ⟨C,hC,fun T σ hT hσ hu => h T σ hT hσ (by linarith)⟩

end Legendre.Density.Moment

namespace Legendre.Zeta
open Complex Set Density.Moment
open scoped BigOperators

/-- Restricted curved density with all analytic multiplicities and every T>=2. -/
theorem huxley_curved_middle_density_epsilon :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (3/4 : ℝ) (5/6), ∀ T : ℝ, 2 ≤ T →
      (zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(3*σ-1)+ε) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := huxley_curved_full_upper_density_epsilon ε hε
  exact ⟨C,hC,fun σ hσ => h σ ⟨hσ.1,by linarith [hσ.2]⟩⟩

/-- Ingham fills the lower real parts, retaining one coefficient on [1/2,5/6]. -/
theorem huxley_curved_restricted_density_epsilon :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1/2 : ℝ) (5/6), ∀ T : ℝ, 2 ≤ T →
      (zeroDensityCount σ T : ℝ) ≤ C*T^(3*(1-σ)/(3*σ-1)+ε) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := huxley_curved_density_epsilon ε hε
  exact ⟨C,hC,fun σ hσ => h σ ⟨hσ.1,by linarith [hσ.2]⟩⟩

end Legendre.Zeta
