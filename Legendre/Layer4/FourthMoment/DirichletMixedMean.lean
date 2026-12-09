/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.CriticalPolynomialMean
public import Legendre.Layer4.FourthMoment.WeightedPrimitive

@[expose] public section
namespace Legendre.Density

open Complex MeasureTheory Set

/-- The coefficient budget of the logarithmic Hilbert endpoint bound. -/
noncomputable def dirichletIndexEnergy (N : ℕ) (a : ℕ → ℂ) : ℝ :=
  Real.pi*(∑ n ∈ Finset.Icc 1 N, (n : ℝ)*‖a n‖^2)+(∑ n ∈ Finset.Icc 1 N, ‖a n‖)^2

/-- Product of two critical Dirichlet polynomials after removing their
exact coefficient pairing. -/
noncomputable def dirichletMixedOffDiagonal (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) : ℂ :=
  dirichletPolynomial N a t*star (dirichletPolynomial N b t)-
    ∑ n ∈ Finset.Icc 1 N, a n*star (b n)

theorem dirichletMixedOffDiagonal_self (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dirichletMixedOffDiagonal N a a t =
      ((‖dirichletPolynomial N a t‖^2-coefficientEnergy (Finset.Icc 1 N) a : ℝ) : ℂ) := by
  simp only [dirichletMixedOffDiagonal,star_def,mul_conj',coefficientEnergy,ofReal_sub,ofReal_sum,ofReal_pow]

private theorem norm_integral_dirichletMixedOffDiagonal_self_le
    (N : ℕ) (a : ℕ → ℂ) (A B : ℝ) :
    ‖∫ t : ℝ in A..B, dirichletMixedOffDiagonal N a a t‖ ≤ 2*dirichletIndexEnergy N a := by
  simp_rw [dirichletMixedOffDiagonal_self]
  rw [intervalIntegral.integral_ofReal]
  have hv : Continuous (fun t => ‖dirichletPolynomial N a t‖^2) :=
    (continuous_dirichletPolynomial N a).norm.pow 2
  rw [Complex.norm_real,Real.norm_eq_abs,intervalIntegral.integral_sub
    (hv.intervalIntegrable A B) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  exact abs_integral_dirichletPolynomial_sub_diagonal_le_index_energy N a A B

private theorem dirichletPolynomial_add_coeff (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    dirichletPolynomial N (fun n => a n+b n) t =
      dirichletPolynomial N a t+dirichletPolynomial N b t := by
  simp only [dirichletPolynomial,exponentialSum,add_mul,Finset.sum_add_distrib]

private theorem dirichletPolynomial_sub_coeff (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    dirichletPolynomial N (fun n => a n-b n) t =
      dirichletPolynomial N a t-dirichletPolynomial N b t := by
  simp only [dirichletPolynomial,exponentialSum,sub_mul,Finset.sum_sub_distrib]

private theorem dirichletPolynomial_const_coeff (N : ℕ) (a : ℕ → ℂ) (c : ℂ) (t : ℝ) :
    dirichletPolynomial N (fun n => c*a n) t = c*dirichletPolynomial N a t := by
  simp only [dirichletPolynomial,exponentialSum,Finset.mul_sum,mul_assoc]

private theorem mul_conj_polarization (x y : ℂ) :
    ((x+y)*star (x+y)-(x-y)*star (x-y))+
      I*((x+I*y)*star (x+I*y)-(x-I*y)*star (x-I*y)) =
      4*(x*star y) := by
  simp only [star_add,star_sub,star_mul,star_def,Complex.conj_I]
  linear_combination -(I_sq : I^2=-1)*(2*x*(starRingEnd ℂ) y-2*y*(starRingEnd ℂ) x)

private theorem dirichletMixedOffDiagonal_polarization (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    let Q := fun x : ℕ → ℂ => dirichletMixedOffDiagonal N x x t
    let p := fun n => a n+b n
    let m := fun n => a n-b n
    let ip := fun n => a n+I*b n
    let im := fun n => a n-I*b n
    (Q p-Q m)+I*(Q ip-Q im) = 4*dirichletMixedOffDiagonal N a b t := by
  dsimp only [dirichletMixedOffDiagonal]
  simp only [dirichletPolynomial_add_coeff,dirichletPolynomial_sub_coeff,dirichletPolynomial_const_coeff]
  let S := Finset.Icc 1 N
  let A := dirichletPolynomial N a t
  let B := dirichletPolynomial N b t
  have hdiag :
      (∑ n ∈ S, (a n+b n)*star (a n+b n))-(∑ n ∈ S, (a n-b n)*star (a n-b n))+
      I*((∑ n ∈ S, (a n+I*b n)*star (a n+I*b n))-(∑ n ∈ S, (a n-I*b n)*star (a n-I*b n))) =
        4*(∑ n ∈ S, a n*star (b n)) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => mul_conj_polarization (a n) (b n))
  linear_combination mul_conj_polarization A B-hdiag

private theorem dirichletIndexEnergy_le_of_norm_le_add (N : ℕ) (a b d : ℕ → ℂ)
    (h : ∀ n, ‖d n‖ ≤ ‖a n‖+‖b n‖) :
    dirichletIndexEnergy N d ≤ 2*(dirichletIndexEnergy N a+dirichletIndexEnergy N b) := by
  let S := Finset.Icc 1 N
  have hsq (n : ℕ) : ‖d n‖^2 ≤ 2*(‖a n‖^2+‖b n‖^2) := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) (h n) 2
    nlinarith only [ht,sq_nonneg (‖a n‖-‖b n‖)]
  have hsum := Finset.sum_le_sum (s := S) (fun n _ =>
    mul_le_mul_of_nonneg_left (hsq n) (Nat.cast_nonneg n))
  have hswap (n : ℕ) : (n : ℝ)*(2*(‖a n‖^2+‖b n‖^2)) =
      2*((n : ℝ)*‖a n‖^2+(n : ℝ)*‖b n‖^2) := by ring
  simp_rw [hswap,← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  have h₁ := mul_le_mul_of_nonneg_left hsum Real.pi_pos.le
  have hm : (∑ n ∈ S, ‖d n‖) ≤ (∑ n ∈ S, ‖a n‖)+(∑ n ∈ S, ‖b n‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun n _ => h n)
  have hx := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hm 2
  have h₂ : (∑ n ∈ S, ‖d n‖)^2 ≤ 2*((∑ n ∈ S, ‖a n‖)^2+(∑ n ∈ S, ‖b n‖)^2) := by
    nlinarith only [hx,sq_nonneg ((∑ n ∈ S, ‖a n‖)-(∑ n ∈ S, ‖b n‖))]
  exact (add_le_add h₁ h₂).trans_eq (by dsimp only [dirichletIndexEnergy,S]; ring)

theorem continuous_dirichletMixedOffDiagonal (N : ℕ) (a b : ℕ → ℂ) :
    Continuous (dirichletMixedOffDiagonal N a b) :=
  ((continuous_dirichletPolynomial N a).mul (continuous_dirichletPolynomial N b).star).sub continuous_const

private theorem norm_integral_dirichletMixedOffDiagonal_le_unscaled
    (N : ℕ) (a b : ℕ → ℂ) (A B : ℝ) :
    ‖∫ t : ℝ in A..B, dirichletMixedOffDiagonal N a b t‖ ≤
      4*(dirichletIndexEnergy N a+dirichletIndexEnergy N b) := by
  let Q := fun d : ℕ → ℂ => ∫ t : ℝ in A..B, dirichletMixedOffDiagonal N d d t
  let R := fun d : ℕ → ℂ => dirichletMixedOffDiagonal N d d
  let p := fun n => a n+b n
  let m := fun n => a n-b n
  let ip := fun n => a n+I*b n
  let im := fun n => a n-I*b n
  let J := ∫ t : ℝ in A..B, dirichletMixedOffDiagonal N a b t
  let K := dirichletIndexEnergy N a+dirichletIndexEnergy N b
  have hI (d : ℕ → ℂ) : IntervalIntegrable (R d) volume A B :=
    (continuous_dirichletMixedOffDiagonal N d d).intervalIntegrable A B
  have hPolar : (Q p-Q m)+I*(Q ip-Q im) = 4*J := by
    have h := intervalIntegral.integral_congr (a := A) (b := B) (μ := volume)
      (fun t _ => dirichletMixedOffDiagonal_polarization N a b t)
    change (∫ t : ℝ in A..B, (R p t-R m t)+I*(R ip t-R im t)) =
      ∫ t : ℝ in A..B, 4*dirichletMixedOffDiagonal N a b t at h
    rw [intervalIntegral.integral_add ((hI p).sub (hI m)) (((hI ip).sub (hI im)).const_mul I),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hI p) (hI m),intervalIntegral.integral_sub (hI ip) (hI im)] at h
    exact h
  have hQ (d : ℕ → ℂ) (hd : ∀ n, ‖d n‖ ≤ ‖a n‖+‖b n‖) : ‖Q d‖ ≤ 4*K := by
    exact (norm_integral_dirichletMixedOffDiagonal_self_le N d A B).trans
      ((mul_le_mul_of_nonneg_left (dirichletIndexEnergy_le_of_norm_le_add N a b d hd)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  have hp := hQ p fun n => norm_add_le _ _
  have hm := hQ m fun n => norm_sub_le _ _
  have hip := hQ ip fun n => by
    simpa only [norm_mul,norm_I,one_mul] using norm_add_le (a n) (I*b n)
  have him := hQ im fun n => by
    simpa only [norm_mul,norm_I,one_mul] using norm_sub_le (a n) (I*b n)
  have hnorm : ‖(Q p-Q m)+I*(Q ip-Q im)‖ ≤ 16*K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul]
    exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hp hm))
      ((norm_sub_le _ _).trans (add_le_add hip him))).trans_eq (by ring)
  rw [hPolar,norm_mul,Complex.norm_ofNat] at hnorm
  change ‖J‖ ≤ 4*K
  linarith only [hnorm]

/-- The budget is monotone in the coefficient magnitudes on the support. -/
theorem dirichletIndexEnergy_mono (N : ℕ) (a b : ℕ → ℂ)
    (h : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ ‖b n‖) :
    dirichletIndexEnergy N a ≤ dirichletIndexEnergy N b := by
  unfold dirichletIndexEnergy
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact Finset.sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h n hn) 2) (Nat.cast_nonneg _)
  · exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_le_sum h) 2

/-- Scaling the coefficient vector scales its budget quadratically. -/
theorem dirichletIndexEnergy_scale (N : ℕ) (a : ℕ → ℂ) (r : ℝ) :
    dirichletIndexEnergy N (fun n => (r : ℂ)*a n) = r^2*dirichletIndexEnergy N a := by
  have he (n : ℕ) : (n : ℝ)*(|r| * ‖a n‖)^2 = r^2*((n : ℝ)*‖a n‖^2) := by
    rw [mul_pow,sq_abs]
    ring
  simp only [dirichletIndexEnergy,norm_mul,Complex.norm_real,Real.norm_eq_abs,he,← Finset.mul_sum]
  rw [mul_pow,sq_abs]
  ring

private theorem dirichletMixedOffDiagonal_balanced_scale (N : ℕ) (a b : ℕ → ℂ)
    {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    dirichletMixedOffDiagonal N (fun n => (r : ℂ)*a n) (fun n => (r⁻¹ : ℝ)*b n) t =
      dirichletMixedOffDiagonal N a b t := by
  have hCancel (x y : ℂ) : ((r : ℂ)*x)*star ((r⁻¹ : ℝ)*y) = x*star y := by
    have hh : star ((r⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [star_mul,hh,ofReal_inv]
    rw [show ((r : ℂ)*x)*(star y*(r : ℂ)⁻¹) = x*star y*((r : ℂ)*(r : ℂ)⁻¹) by ring,
      mul_inv_cancel₀ (ofReal_ne_zero.2 hr),mul_one]
  simp only [dirichletMixedOffDiagonal,dirichletPolynomial_const_coeff,hCancel]

/-- A smooth common time weight in the mixed Dirichlet-polynomial mean.
The two coefficient budgets can be balanced by any positive scale. -/
theorem norm_integral_dirichletMixedOffDiagonal_weighted_le
    (N : ℕ) (a b : ℕ → ℂ) {A B : ℝ} (hAB : A ≤ B)
    {w : ℝ → ℂ} (hw : ContDiff ℝ 1 w) {r : ℝ} (hr : 0 < r) :
    ‖∫ t : ℝ in A..B, w t*dirichletMixedOffDiagonal N a b t‖ ≤
      4*(r^2*dirichletIndexEnergy N a+(r⁻¹)^2*dirichletIndexEnergy N b)*
        (‖w B‖+(∫ t : ℝ in A..B, ‖deriv w t‖)) := by
  apply norm_integral_mul_le_of_bounded_primitive hAB
    (continuous_dirichletMixedOffDiagonal N a b) hw
  intro t _
  have hb := norm_integral_dirichletMixedOffDiagonal_le_unscaled N
    (fun n => (r : ℂ)*a n) (fun n => (r⁻¹ : ℝ)*b n) A t
  simp_rw [dirichletMixedOffDiagonal_balanced_scale N a b hr.ne',dirichletIndexEnergy_scale] at hb
  exact hb

end Legendre.Density
