/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.XiSquareLimit
public import Legendre.Layer4.XiFiniteContinuity

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Filter Set Density.Moment
open scoped Topology

/-- A summable majorant uniform on compact intervals of critical heights. -/
theorem xiSquareIntegralTerm_majorant (T : ℝ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n, ∀ t : ℝ, |t| ≤ T →
      ‖xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n‖ ≤ b n := by
  let K := 10816*Density.GammaBounds.gammaGaussianConstant
  let a := fun n => ‖LSeries.term zetaSquareCoefficient (3/2 : ℂ) n‖
  let G := ∫ u : ℝ, momentGaussian u
  let b := fun n => K*(T+2)*a n*G
  have hK : 0 ≤ K := by unfold K Density.GammaBounds.gammaGaussianConstant; positivity
  have ha : Summable a := (zetaSquareCoefficient_summable (s := (3/2 : ℂ)) (by norm_num)).norm
  have hb : Summable b := (ha.mul_left (K*(T+2))).mul_right G
  refine ⟨b,hb,?_⟩
  intro n t ht
  rw [xiSquareIntegralTerm,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le_one).trans
  unfold b G
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (momentGaussian_integrable.const_mul _)
  filter_upwards with u
  apply (xiSquareSeriesTerm_bound (by simp) n u).trans
  apply mul_le_mul_of_nonneg_right _ (momentGaussian_pos u).le
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hK
  simpa using ht

/-- Continuity of the entire smoothed square on bounded critical segments. -/
theorem xiSmoothedZetaSquare_continuousOn (T : ℝ) (hT : 1 ≤ T) :
    ContinuousOn (fun t : ℝ => xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)) (Icc (-T) T) := by
  obtain ⟨b,hb,h⟩ := xiSquareIntegralTerm_majorant T
  let f := fun n : ℕ => fun t : ℝ => xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  have hc (n : ℕ) : ContinuousOn (f n) (Icc (-T) T) := by
    cases n with
    | zero => simpa [f] using (continuousOn_const (s := Icc (-T) T) (c := (0 : ℂ)))
    | succ n =>
      simpa [f] using xiFiniteSquare_continuousOn {n+1}
        (by intro i hi; simp only [Finset.mem_singleton] at hi; omega) T hT
  apply (continuousOn_tsum hc hb (fun n t ht => h n t (abs_le.mpr ht))).congr
  intro t _
  exact xiSmoothedZetaSquare_series (by simp)

/-- The absolutely convergent line gives one majorant for every finite
subsum on a compact height interval. -/
theorem xiFiniteSquare_uniform_bound (T : ℝ) :
    ∃ B : ℝ, ∀ (S : Finset ℕ) (t : ℝ), |t| ≤ T →
      ‖∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n‖ ≤ B := by
  obtain ⟨b,hb,h⟩ := xiSquareIntegralTerm_majorant T
  refine ⟨∑' n, b n,?_⟩
  intro S t ht
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun n _ => h n t ht)).trans
    (hb.sum_le_tsum S (fun n _ => (norm_nonneg _).trans (h n t ht)))

/-- Pass the critical-line contour expansion through a weighted height integral. -/
theorem tendsto_integral_xiSquare_partial_mul (T : ℝ) (hT : 1 ≤ T)
    (M : ℕ) (hM : 1 ≤ M) (w : ℝ → ℂ) (hw : Continuous w) :
    Tendsto (fun j : ℕ => ∫ t : ℝ in T/2..T,
      (∑ n ∈ Finset.Icc 1 (2^j*M), xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)*w t)
      atTop (𝓝 (∫ t : ℝ in T/2..T, xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)*w t)) := by
  obtain ⟨B,hB⟩ := xiFiniteSquare_uniform_bound T
  have hsub : Set.uIoc (T/2) T ⊆ Icc (-T) T := by
    rw [uIoc_of_le (by linarith : T/2 ≤ T)]
    exact fun t ht => ⟨by linarith only [ht.1,hT],ht.2⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => B*‖w t‖)
  · filter_upwards with j
    exact (((xiFiniteSquare_continuousOn _ (fun _ hn => (Finset.mem_Icc.mp hn).1) T hT).mono
      hsub).mul hw.continuousOn).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards with j
    filter_upwards with t
    intro ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _ _ (abs_le.mpr (hsub ht))) (norm_nonneg _)
  · exact (continuous_const.mul hw.norm).intervalIntegrable _ _
  · filter_upwards with t
    intro _
    exact (xiSquare_partial_limit M hM t).mul_const (w t)

/-- A uniform estimate for finite tails survives removal of the upper cutoff. -/
theorem norm_integral_xiSquare_tail_mul_le (T : ℝ) (hT : 1 ≤ T)
    (M : ℕ) (hM : 1 ≤ M) (w : ℝ → ℂ) (hw : Continuous w) (A : ℝ)
    (hA : ∀ N : ℕ, M ≤ N → ‖∫ t : ℝ in T/2..T,
      (∑ n ∈ Finset.Ioc M N, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)*w t‖ ≤ A) :
    ‖∫ t : ℝ in T/2..T, (xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-
      ∑ n ∈ Finset.Icc 1 M, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)*w t‖ ≤ A := by
  let H := fun N : ℕ => fun t : ℝ =>
    ∑ n ∈ Finset.Icc 1 N, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let F := fun t : ℝ => xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)
  have hsub : uIcc (T/2) T ⊆ Icc (-T) T := by
    rw [uIcc_of_le (by linarith : T/2 ≤ T)]
    exact fun t ht => ⟨by linarith only [ht.1,hT],ht.2⟩
  have hI (N : ℕ) : IntervalIntegrable (fun t => H N t*w t) volume (T/2) T :=
    (((xiFiniteSquare_continuousOn _ (fun _ hn => (Finset.mem_Icc.mp hn).1) T hT).mono
      hsub).mul hw.continuousOn).intervalIntegrable
  have hF : IntervalIntegrable (fun t => F t*w t) volume (T/2) T :=
    (((xiSmoothedZetaSquare_continuousOn T hT).mono hsub).mul hw.continuousOn).intervalIntegrable
  change ‖∫ t : ℝ in T/2..T, (F t-H M t)*w t‖ ≤ A
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hF (hI M)]
  apply le_of_tendsto ((tendsto_integral_xiSquare_partial_mul T hT M hM w hw).sub_const
    (∫ t : ℝ in T/2..T, H M t*w t)).norm
  filter_upwards with j
  let N := 2^j*M
  have hMN : M ≤ N := Nat.le_mul_of_pos_left M (by positivity)
  have he : Finset.Ioc M N = Finset.Icc 1 N \ Finset.Icc 1 M := by
    ext n
    simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hDiff (t : ℝ) : H N t-H M t =
      ∑ n ∈ Finset.Ioc M N, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n := by
    rw [he,Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc le_rfl hMN)]
  change ‖(∫ t : ℝ in T/2..T, H N t*w t)-(∫ t : ℝ in T/2..T, H M t*w t)‖ ≤ A
  rw [← intervalIntegral.integral_sub (hI N) (hI M)]
  simp_rw [← sub_mul,hDiff]
  exact hA N hMN

end Legendre.Zeta
