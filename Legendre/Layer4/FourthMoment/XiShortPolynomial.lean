/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiFiniteLeftMean
public import Legendre.Layer4.XiSharpHeadMean
public import Legendre.Layer4.XiTailAssembly
public import Legendre.Layer4.DyadicPartition
public import Legendre.Layer4.XiSquareLimit
public import Legendre.Layer4.PositiveLimit

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment Filter
open scoped Topology

/-- The diagonal energy of a set of critical zeta-square coefficients. -/
noncomputable def xiCriticalEnergy (S : Finset ℕ) : ℝ :=
  coefficientEnergy S (verticalCoefficients zetaSquareCoefficient (1/2))

/-- The unsmoothed divisor polynomial on the critical line. -/
noncomputable def xiCriticalPolynomial (M : ℕ) (t : ℝ) : ℂ :=
  subsetPolynomial (Finset.Icc 1 M) (verticalCoefficients zetaSquareCoefficient (1/2)) t

private theorem xi_norm_add_add_sq_le (x y z : ℂ) :
    ‖x+y+z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have h := (norm_add_le (x+y) z).trans
    (add_le_add_left (norm_add_le x y) ‖z‖)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖y‖-‖z‖)]

private theorem xi_finite_head_middle (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, f n) =
      (∑ n ∈ Finset.Icc 1 M, f n)+(∑ n ∈ Finset.Ioc M N, f n) := by
  classical
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
    apply Finset.disjoint_left.2
    intro n h₁ h₂
    exact (not_lt_of_ge (Finset.mem_Icc.mp h₁).2) (Finset.mem_Ioc.mp h₂).1
  have he : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union]
    omega
  rw [he,Finset.sum_union hdisj]

/-- The exact normalized xi contour is close in mean square to a short
divisor polynomial. The bound retains the weighted quarter-line energy of
the left remainder, the omitted critical energy, and the dyadic tail. -/
theorem xiSmoothedZetaSquare_short_quarter_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      1 ≤ Real.log N → 10*T ≤ N → (N : ℝ) ≤ 16*T →
      IntegrableOn (fun t : ℝ => ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I) -
        xiCriticalPolynomial M t‖^2) (Icc (T/2) T) ∧
      (∫ t in Icc (T/2) T, ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I) -
        xiCriticalPolynomial M t‖^2) ≤
        C*T*(T^(-(1/2 : ℝ))*coefficientEnergy (Finset.Icc 1 M)
          (verticalCoefficients zetaSquareCoefficient (1/4))+
          xiCriticalEnergy (Finset.Ioc M N)+(1+Real.log N)^3) := by
  obtain ⟨CL,hCL,hleft⟩ := xiFiniteSquare_left_error_quarter_mean
  obtain ⟨CH,hCH,hmid⟩ := xiFiniteSquare_head_subset_mean
  obtain ⟨CT,hCT,htail⟩ := xiFiniteSquare_tail_assembly
  let C := 51*(CL+CH+CT)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro M N T hT hM hMT hlog hNlo hNhi
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hMN : M ≤ N := by exact_mod_cast (show (M : ℝ) ≤ N by linarith only [hMT,hT,hNlo])
  have hN : 1 ≤ N := hM.trans hMN
  let A := Finset.Icc 1 M
  let B := Finset.Ioc M N
  let Iₜ := Icc (T/2) T
  let x := fun t : ℝ => (∑ n ∈ A, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)-xiCriticalPolynomial M t
  let y := fun t : ℝ => ∑ n ∈ B, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let z := fun J : ℕ => fun t : ℝ => ∑ j ∈ Finset.range J,
    ∑ n ∈ Finset.Ioc (2^j*N) (2^(j+1)*N), xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let P := fun J : ℕ => fun t : ℝ => (∑ n ∈ Finset.Icc 1 (2^J*N),
    xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)-xiCriticalPolynomial M t
  let f := fun t : ℝ => ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)-xiCriticalPolynomial M t‖^2
  let g := fun J t => ‖P J t‖^2
  let L := T^(-(1/2 : ℝ))*coefficientEnergy A (verticalCoefficients zetaSquareCoefficient (1/4))
  let H := xiCriticalEnergy B
  let R := (1+Real.log N)^3
  have hE (S : Finset ℕ) : 0 ≤ xiCriticalEnergy S := by
    unfold xiCriticalEnergy coefficientEnergy
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ L := mul_nonneg (Real.rpow_nonneg hT₀.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hH : 0 ≤ H := hE B
  have hR : 0 ≤ R := by dsimp [R]; exact pow_nonneg (by linarith only [hlog]) _
  have hbound : 0 ≤ C*T*(L+H+R) := by positivity
  have hB : B ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨hM.trans hlo.le,hhi⟩
  have hposA (n : ℕ) (hn : n ∈ A) : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hposB (n : ℕ) (hn : n ∈ B) : 1 ≤ n := (Finset.mem_Icc.mp (hB hn)).1
  have hpoly : Continuous (xiCriticalPolynomial M) := subsetPolynomial_continuous _ _
  have hsub : Iₜ ⊆ Icc (-T) T := fun t ht => ⟨by linarith only [ht.1,hT],ht.2⟩
  have hxc : ContinuousOn x (Icc (-T) T) :=
    (xiFiniteSquare_continuousOn A hposA T hT).sub hpoly.continuousOn
  have hyc : ContinuousOn y (Icc (-T) T) := xiFiniteSquare_continuousOn B hposB T hT
  have hzc (J : ℕ) : ContinuousOn (z J) (Icc (-T) T) := by
    apply continuousOn_finsetSum
    intro j hj
    apply xiFiniteSquare_continuousOn _ _ T hT
    intro n hn
    have hh := (Finset.mem_Ioc.mp hn).1
    omega
  have hPc (J : ℕ) : ContinuousOn (P J) (Icc (-T) T) :=
    (xiFiniteSquare_continuousOn _ (fun _ hn => (Finset.mem_Icc.mp hn).1) T hT).sub hpoly.continuousOn
  have hgi (J : ℕ) : Integrable (g J) (volume.restrict Iₜ) :=
    ((hPc J).norm.pow 2).integrableOn_Icc.mono_set hsub
  have hP (J : ℕ) (t : ℝ) : P J t = x t+y t+z J t := by
    dsimp only [P,x,y,z,A,B]
    rw [moment_dyadic_partition N J hN,xi_finite_head_middle M N hM hMN]
    ring
  have hgb (J : ℕ) : (∫ t in Iₜ, g J t) ≤ C*T*(L+H+R) := by
    have hxI : IntegrableOn (fun t => ‖x t‖^2) Iₜ := (hxc.norm.pow 2).integrableOn_Icc.mono_set hsub
    have hyI : IntegrableOn (fun t => ‖y t‖^2) Iₜ := (hyc.norm.pow 2).integrableOn_Icc.mono_set hsub
    have hzIall : IntegrableOn (fun t => ‖z J t‖^2) (Icc (-T) T) :=
      ((hzc J).norm.pow 2).integrableOn_Icc
    have hzI := hzIall.mono_set hsub
    have hmain : (∫ t in Iₜ, g J t) ≤
        3*((∫ t in Iₜ, ‖x t‖^2)+(∫ t in Iₜ, ‖y t‖^2)+(∫ t in Iₜ, ‖z J t‖^2)) := by
      calc
        _ ≤ ∫ t in Iₜ, (3 : ℝ)*(‖x t‖^2+‖y t‖^2+‖z J t‖^2) := by
          apply integral_mono (hgi J) (((hxI.add hyI).add hzI).const_mul _)
          intro t
          change ‖P J t‖^2 ≤ _
          rw [hP]
          exact xi_norm_add_add_sq_le _ _ _
        _ = _ := by
          have hxy : IntegrableOn (fun t : ℝ => ‖x t‖^2+‖y t‖^2) Iₜ := hxI.add hyI
          have hadd : (∫ t in Iₜ, ‖x t‖^2+‖y t‖^2+‖z J t‖^2) =
              (∫ t in Iₜ, ‖x t‖^2+‖y t‖^2)+(∫ t in Iₜ, ‖z J t‖^2) := integral_add hxy hzI
          rw [integral_const_mul,hadd,integral_add hxI hyI]
    have hx : (∫ t in Iₜ, ‖x t‖^2) ≤ CL*((M : ℝ)+T)*L := by
      simpa only [x,L,xiCriticalPolynomial,mul_assoc] using
        hleft M T hT A (fun _ hn => hn)
    have hy : (∫ t in Iₜ, ‖y t‖^2) ≤ CH*((N : ℝ)+T)*H := hmid N T hT hlog hNlo hNhi B hB
    have hz : (∫ t in Iₜ, ‖z J t‖^2) ≤ CT*((N : ℝ)+T)*R := by
      apply (setIntegral_mono_set hzIall (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)).trans
      exact htail N hN T hT hNlo J
    have hscale : (N : ℝ)+T ≤ 17*T := by linarith only [hNhi]
    have hm : (M : ℝ)+T ≤ 17*T := by linarith only [hMT,hT]
    have hx' : CL*((M : ℝ)+T)*L ≤ CL*(17*T)*L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hCL.le) hL
    have hy' : CH*((N : ℝ)+T)*H ≤ CH*(17*T)*H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hCH.le) hH
    have hz' : CT*((N : ℝ)+T)*R ≤ CT*(17*T)*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hCT.le) hR
    apply hmain.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hx.trans hx') (hy.trans hy'))
      (hz.trans hz')) (by norm_num : (0 : ℝ) ≤ 3)).trans
    dsimp only [C]
    nlinarith only [mul_nonneg (mul_nonneg hT₀.le hCL.le) hH,
      mul_nonneg (mul_nonneg hT₀.le hCL.le) hR,mul_nonneg (mul_nonneg hT₀.le hCH.le) hL,
      mul_nonneg (mul_nonneg hT₀.le hCH.le) hR,mul_nonneg (mul_nonneg hT₀.le hCT.le) hL,
      mul_nonneg (mul_nonneg hT₀.le hCT.le) hH]
  exact moment_integral_limit_bound g f (volume.restrict Iₜ) _ hbound hgi (fun _ _ => sq_nonneg _)
    (fun t => (((xiSquare_partial_limit N hN t).sub tendsto_const_nhds).norm).pow 2) hgb

/-- The exact normalized xi contour is close in mean square to a short
divisor polynomial. The errors are the left-line remainder, the omitted
critical coefficient energy, and the dyadic tail beyond the height cutoff. -/
theorem xiSmoothedZetaSquare_short_polynomial_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      1 ≤ Real.log N → 10*T ≤ N → (N : ℝ) ≤ 16*T →
      IntegrableOn (fun t : ℝ => ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I) -
        xiCriticalPolynomial M t‖^2) (Icc (T/2) T) ∧
      (∫ t in Icc (T/2) T, ‖xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I) -
        xiCriticalPolynomial M t‖^2) ≤
        C*T*(√((M : ℝ)/T)*xiCriticalEnergy (Finset.Icc 1 M)+
          xiCriticalEnergy (Finset.Ioc M N)+(1+Real.log N)^3) := by
  obtain ⟨C,hC,h⟩ := xiSmoothedZetaSquare_short_quarter_mean
  refine ⟨C,hC,?_⟩
  intro M N T hT hM hMT hlog hNlo hNhi
  obtain ⟨hint,herr⟩ := h M N T hT hM hMT hlog hNlo hNhi
  refine ⟨hint,herr.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (add_le_add_left
    (scaled_critical_vertical_energy_left_le M (Finset.Icc 1 M) Subset.rfl T
      (zero_lt_one.trans_le hT)) _) _

end Legendre.Zeta
