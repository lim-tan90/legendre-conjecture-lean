/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiCriticalInterference
public import Legendre.Layer4.FourthMoment.XiMellinMixedMean

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- Cancellation on a signed contour when the entire frequency rectangle
lies below the Gamma slope. Shifting by the Mellin height only rotates
the first coefficient vector, preserving its absolute mass. -/
theorem norm_integral_xiPhase_contour_pair_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T c : ℝ), 1 ≤ T → -(1/4 : ℝ) ≤ c → c ≤ 1 → c ≠ 0 →
      ∀ (S U : Finset ℕ) (a b : ℕ → ℂ),
      (∀ n ∈ S, ∀ m ∈ U, ∀ t ∈ Icc (T/2) T,
        1+Real.log n+Real.log m ≤ xiCriticalFrequency t) →
      ‖∫ t : ℝ in T/2..T,
        (∫ u : ℝ, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*
          subsetPolynomial S a (t+u))*(xiCriticalPhase t*subsetPolynomial U b t)‖ ≤
        (C/|c|)*T^c*(∑ n ∈ S, ‖a n‖)*(∑ m ∈ U, ‖b m‖) := by
  obtain ⟨B,hB,hMean⟩ := norm_integral_xiMellinKernel_mul_le_of_bounded_primitive
  let G := ∫ u : ℝ, momentGaussian u
  have hG : 0 < G := momentGaussian_integral_pos
  refine ⟨2*B*G,by positivity,?_⟩
  intro T c hT hc₁ hc₂ hc₀ S U a b hgap
  let P := subsetPolynomial S a
  let Q := fun t => xiCriticalPhase t*subsetPolynomial U b t
  let K := 2*(∑ n ∈ S, ‖a n‖)*(∑ m ∈ U, ‖b m‖)
  have hp : Continuous P := subsetPolynomial_continuous _ _
  have hθ := continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
  have hq : Continuous Q := hθ.mul (subsetPolynomial_continuous _ _)
  have hQ (t : ℝ) : ‖Q t‖ ≤ ∑ m ∈ U, ‖b m‖ := by
    dsimp only [Q]
    rw [
      norm_mul,norm_xiCriticalPhase,one_mul]
    exact subsetPolynomial_norm U b t
  apply (xiMellinKernel_contour_transfer (B := B) (K := K) hT hc₁ hc₂ hc₀ P Q hp hq
    (subsetPolynomial_norm S a) hQ ?_).trans_eq
  · dsimp only [G,K]
    ring
  intro u
  let g := fun t => P (t+u)*Q t
  have hg : Continuous g := (hp.comp (continuous_id.add continuous_const)).mul hq
  have hPrim (x : ℝ) (hx : x ∈ Icc (T/2) T) : ‖∫ t in T/2..x, g t‖ ≤ K := by
    let d := fun n => a n*realPhase (-Real.log n) u
    have h := norm_integral_xiCriticalPhase_pair_le S U d b
      (show 0 < T/2 by linarith only [hT]) hx.1
      (fun n hn m hm t ht => hgap n hn m hm t ⟨ht.1,ht.2.trans hx.2⟩)
    have he (t : ℝ) : g t = subsetPolynomial S d t*Q t := by
      dsimp only [g,P,d]
      rw [subsetPolynomial_add]
    simp_rw [he]
    exact h.trans_eq (by simp [d,K,norm_realPhase])
  exact (hMean T c u K hT hc₁ hc₂ hc₀ g hg hPrim).trans_eq (by ring)

end Legendre.Zeta
