/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Local epsilon-loss count for actual short Dirichlet blocks with divisor-type
coefficients. The constant is uniform in the block, real parts and threshold.
-/
module
public import Legendre.Layer4.HuxleyWindowBlockEpsilon

@[expose] public section
namespace Legendre.Density.Moment
open Complex Set
open scoped BigOperators

/-- Classical curved exponent for actual short blocks, with a uniform bounded-power loss. -/
theorem huxley_short_block_epsilon_count (r : ℕ) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 2 ≤ T → 3/4 ≤ σ → σ ≤ 5/6 →
      ∀ U : ℕ, T^δ ≤ (U : ℝ) → (U : ℝ) ≤ T^(1/2 : ℝ) →
      ∀ a : ℕ → ℂ, (∀ n ∈ Finset.Ioc U (2*U), ‖a n‖ ≤ (n.divisors.card : ℝ)^r) →
      ∀ W : ℝ, 0 < W → W ≤ 1 → ∀ {ι : Type*} (S : Finset ι) (t β : ι → ℝ),
      (∀ i ∈ S, |t i| ≤ T) → (∀ i ∈ S, β i ∈ Icc σ 1) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i-t j|) →
      (∀ i ∈ S, W ≤ ‖∑ n ∈ Finset.Ioc U (2*U),
        a n*(n : ℂ)^(-((β i : ℂ)+(t i : ℂ)*I))‖) →
      (S.card : ℝ) ≤ C/W^(6*huxleyPowerBudget δ)*T^(huxleyCurvedExponent σ+ε) := by
  let K := huxleyPowerBudget δ
  have hK : 1 ≤ K := by dsimp [K,huxleyPowerBudget]; omega
  obtain ⟨C,hC,h⟩ := huxley_window_block_epsilon_count r K hK ε hε
  refine ⟨C,hC,?_⟩
  intro T σ hT hσ hσu U hUlo hUhi
  have hU : 1 ≤ U := by
    exact_mod_cast (Real.one_le_rpow (show 1 ≤ T by linarith) hδ.le).trans hUlo
  obtain ⟨k,hk,hkK,hlo,hhi⟩ := huxley_short_length_power T δ σ U hT hδ hUlo hUhi hσ hσu
  exact h T σ hT hσ (by linarith) U k hU hk hkK hlo hhi

end Legendre.Density.Moment
