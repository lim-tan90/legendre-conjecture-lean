/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.UnitPhaseIntegral
public import Legendre.Layer4.FourthMoment.XiCriticalPhaseDerivative
public import Legendre.Layer4.FourthMoment.XiShortPolynomial
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

private theorem realPhase_hasDerivAt (r t : ℝ) :
    HasDerivAt (realPhase r) (I*(r : ℂ)*realPhase r t) t := by
  have h := ((((hasDerivAt_id t).ofReal_comp).mul_const (r : ℂ)).mul_const I).cexp
  have he : realPhase r = fun y : ℝ => exp ((y : ℂ)*(r : ℂ)*I) := by
    funext y
    simp only [realPhase,Complex.ofReal_mul]
  rw [he]
  simp only [id_eq,ofReal_one,one_mul] at h
  convert h using 1
  ring

private theorem realPhase_add_frequency (a b t : ℝ) :
    realPhase a t*realPhase b t = realPhase (a+b) t := by
  rw [realPhase,realPhase,realPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The actual Gamma phase cancels against a fixed logarithmic frequency
on any positive interval where the resulting slope is at least one. -/
theorem norm_integral_xiCriticalPhase_log_phase_le (A B w : ℝ) (hA : 0 < A)
    (hAB : A ≤ B) (hgap : ∀ t ∈ Icc A B, 1 ≤ xiCriticalFrequency t+w) :
    ‖∫ t : ℝ in A..B, xiCriticalPhase t*realPhase w t‖ ≤ 2 := by
  let ν := fun t => xiCriticalFrequency t+w
  have hν : ContDiff ℝ 1 ν := xiCriticalFrequency_contDiff.add contDiff_const
  have hνmon : MonotoneOn ν (Ici 0) := by
    intro s hs t ht hst
    exact add_le_add_left (xiCriticalFrequency_monotone hs ht hst) _
  have hinc (t : ℝ) (ht : t ∈ Icc A B) : 0 ≤ deriv ν t := by
    have h := hνmon.derivWithin_nonneg (x := t)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds (hA.trans_le ht.1))] at h
  have hp (t : ℝ) (_ht : t ∈ Icc A B) :
      HasDerivAt (fun t : ℝ => xiCriticalPhase t*realPhase w t)
        (I*(ν t : ℂ)*(xiCriticalPhase t*realPhase w t)) t := by
    convert (xiCriticalPhase_hasDerivAt t).mul (realPhase_hasDerivAt w t) using 1
    simp only [ν,Complex.ofReal_add]
    ring
  simpa only [div_one] using norm_integral_unit_phase_le hAB (by norm_num : (0 : ℝ) < 1) hν hgap hinc hp
    (fun t _ => by rw [norm_mul,norm_xiCriticalPhase,norm_realPhase,mul_one])

/-- Bilinear phase cancellation for arbitrary finite supports below
the stationary frequency, uniformly on every positive subinterval. -/
theorem norm_integral_xiCriticalPhase_pair_le (S U : Finset ℕ) (a b : ℕ → ℂ)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hgap : ∀ n ∈ S, ∀ m ∈ U, ∀ t ∈ Icc A B,
      1+Real.log n+Real.log m ≤ xiCriticalFrequency t) :
    ‖∫ t : ℝ in A..B, subsetPolynomial S a t*(xiCriticalPhase t*subsetPolynomial U b t)‖ ≤
      2*(∑ n ∈ S, ‖a n‖)*(∑ m ∈ U, ‖b m‖) := by
  let F := fun n m : ℕ => fun t : ℝ => (a n*b m)*
    (xiCriticalPhase t*realPhase (-(Real.log n+Real.log m)) t)
  have hphase : Continuous xiCriticalPhase := continuous_iff_continuousAt.2
    (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
  have hF (n m : ℕ) : Continuous (F n m) :=
    continuous_const.mul (hphase.mul (continuous_realPhase _))
  have hpoint (t : ℝ) :
      subsetPolynomial S a t*(xiCriticalPhase t*subsetPolynomial U b t) = ∑ n ∈ S, ∑ m ∈ U, F n m t := by
    unfold subsetPolynomial exponentialSum
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro m hm
    dsimp only [F]
    rw [show -(Real.log n+Real.log m) = -Real.log n+(-Real.log m) by ring,
      ← realPhase_add_frequency]
    ring
  have hInt : (∫ t : ℝ in A..B, subsetPolynomial S a t*(xiCriticalPhase t*subsetPolynomial U b t)) =
      ∑ n ∈ S, ∑ m ∈ U, (a n*b m)*
        (∫ t : ℝ in A..B, xiCriticalPhase t*realPhase (-(Real.log n+Real.log m)) t) := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum (s := S) (fun n _ =>
      (continuous_finsetSum U fun m _ => hF n m).intervalIntegrable (μ := volume) _ _)]
    apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum (s := U) (fun m _ =>
      (hF n m).intervalIntegrable (μ := volume) _ _)]
    apply Finset.sum_congr rfl
    intro m hm
    exact intervalIntegral.integral_const_mul _ _
  rw [hInt]
  have hkernel (n m : ℕ) (hn : n ∈ S) (hm : m ∈ U) :
      ‖∫ t : ℝ in A..B, xiCriticalPhase t*realPhase (-(Real.log n+Real.log m)) t‖ ≤ 2 := by
    apply norm_integral_xiCriticalPhase_log_phase_le _ _ _ hA hAB
    intro t ht
    linarith only [hgap n hn m hm t ht]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ U, (2*‖a n‖)*‖b m‖ := by
      apply Finset.sum_le_sum
      intro n hn
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro m hm
      rw [norm_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_left (hkernel n m hn hm) (by positivity)).trans_eq (by ring)
    _ = 2*(∑ n ∈ S, ‖a n‖)*(∑ m ∈ U, ‖b m‖) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,← Finset.mul_sum]

/-- If the short polynomial's largest logarithmic pair lies below the
Gamma phase slope, its cross integral costs at most length times energy. -/
theorem norm_integral_xiCriticalPhase_mul_polynomial_sq_le_absolute_mass (M : ℕ)
    (T : ℝ) (hT : 0 < T) (hgap : ∀ t ∈ Icc (T/2) T, 1+2*Real.log M ≤ xiCriticalFrequency t) :
    ‖∫ t : ℝ in T/2..T, xiCriticalPhase t*(xiCriticalPolynomial M t)^2‖ ≤
      2*(∑ n ∈ Finset.Icc 1 M, ‖verticalCoefficients zetaSquareCoefficient (1/2) n‖)^2 := by
  let S := Finset.Icc 1 M
  let a := verticalCoefficients zetaSquareCoefficient (1/2)
  have h := norm_integral_xiCriticalPhase_pair_le S S a a
    (show 0 < T/2 by positivity) (show T/2 ≤ T by linarith only [hT]) (by
    intro n hn m hm t ht
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have h₁ := Real.log_le_log hn₀ (show (n : ℝ) ≤ M by exact_mod_cast (Finset.mem_Icc.mp hn).2)
    have h₂ := Real.log_le_log hm₀ (show (m : ℝ) ≤ M by exact_mod_cast (Finset.mem_Icc.mp hm).2)
    linarith only [h₁,h₂,hgap t ht])
  have he (t : ℝ) : xiCriticalPhase t*(xiCriticalPolynomial M t)^2 =
      subsetPolynomial S a t*(xiCriticalPhase t*subsetPolynomial S a t) := by
    change xiCriticalPhase t*(xiCriticalPolynomial M t)^2 =
      xiCriticalPolynomial M t*(xiCriticalPhase t*xiCriticalPolynomial M t)
    ring
  simp_rw [he]
  exact h.trans_eq (by dsimp only [S,a]; ring)

/-- If the short polynomial's largest logarithmic pair lies below the
Gamma phase slope, its cross integral costs at most length times energy. -/
theorem norm_integral_xiCriticalPhase_mul_polynomial_sq_le (M : ℕ)
    (T : ℝ) (hT : 0 < T) (hgap : ∀ t ∈ Icc (T/2) T, 1+2*Real.log M ≤ xiCriticalFrequency t) :
    ‖∫ t : ℝ in T/2..T, xiCriticalPhase t*(xiCriticalPolynomial M t)^2‖ ≤
      2*(M : ℝ)*xiCriticalEnergy (Finset.Icc 1 M) := by
  refine (norm_integral_xiCriticalPhase_mul_polynomial_sq_le_absolute_mass M T hT hgap).trans ?_
  let S := Finset.Icc 1 M
  let a := verticalCoefficients zetaSquareCoefficient (1/2)
  have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun n => ‖a n‖)
  rw [show S.card = M by simp [S,Nat.card_Icc]] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by
    dsimp only [xiCriticalEnergy,coefficientEnergy]
    ring)

end Legendre.Zeta
