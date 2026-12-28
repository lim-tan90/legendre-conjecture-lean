/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DirichletMixedMean
public import Legendre.Layer4.FourthMoment.XiMellinKernelDerivative
public import Legendre.Layer4.GaussianMean

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

private theorem dirichletPolynomial_shifted_coeff (N : ℕ) (a : ℕ → ℂ) (t u : ℝ) :
    dirichletPolynomial N a (t+u) =
      dirichletPolynomial N (fun n => a n*realPhase (-Real.log (n : ℝ)) u) t := by
  unfold dirichletPolynomial exponentialSum
  apply Finset.sum_congr rfl
  intro n hn
  rw [realPhase_add]
  ring

/-- A time-shifted mixed Dirichlet mean against the signed ξ Mellin kernel.
The bound separates the coefficient pairing and the index-energy budgets. -/
theorem norm_integral_xiMellinKernel_mix_dirichlet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T c u : ℝ), 1 ≤ T → -(1/4 : ℝ) ≤ c → c ≤ 1 → c ≠ 0 →
      ∀ (N : ℕ) (a b : ℕ → ℂ) (r : ℝ), 0 < r →
      ‖∫ t : ℝ in T/2..T, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*
        (dirichletPolynomial N a (t+u)*star (dirichletPolynomial N b t))‖ ≤
        (C/|c|)*T^c*momentGaussian u*
          (4*(r^2*dirichletIndexEnergy N a+(r⁻¹)^2*dirichletIndexEnergy N b)+
            (T/2)*(∑ n ∈ Finset.Icc 1 N, ‖a n‖*‖b n‖)) := by
  obtain ⟨C,hC,hM⟩ := norm_integral_xiMellinKernel_mul_le_of_bounded_primitive
  refine ⟨C,hC,?_⟩
  intro T c u hT hc₁ hc₂ hc₀ N a b r hr
  let S := Finset.Icc 1 N
  let a' := fun n => a n*realPhase (-Real.log (n : ℝ)) u
  let g := fun t => dirichletPolynomial N a (t+u)*star (dirichletPolynomial N b t)
  let D := ∑ n ∈ S, a' n*star (b n)
  let R := dirichletMixedOffDiagonal N a' b
  let K := 4*(r^2*dirichletIndexEnergy N a+(r⁻¹)^2*dirichletIndexEnergy N b)
  let L := ∑ n ∈ S, ‖a n‖*‖b n‖
  let H := K+(T/2)*L
  have hg : Continuous g :=
    ((continuous_dirichletPolynomial N a).comp (continuous_id.add continuous_const)).mul
      (continuous_dirichletPolynomial N b).star
  have hR : Continuous R := continuous_dirichletMixedOffDiagonal N a' b
  have ha' (n : ℕ) : ‖a' n‖ = ‖a n‖ := by simp [a',norm_realPhase]
  have hD : ‖D‖ ≤ L := by
    exact (norm_sum_le _ _).trans_eq (by simp [ha',L])
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsplit (t : ℝ) : g t = R t+D := by
    dsimp only [g,R,D,a',S,dirichletMixedOffDiagonal]
    rw [dirichletPolynomial_shifted_coeff,sub_add_cancel]
  have hP (x : ℝ) (hx : x ∈ Icc (T/2) T) : ‖∫ t in T/2..x, g t‖ ≤ H := by
    have hRnorm : ‖∫ t in T/2..x, R t‖ ≤ K := by
      have h := norm_integral_dirichletMixedOffDiagonal_weighted_le N a' b hx.1
        (w := fun _ : ℝ => (1 : ℂ)) contDiff_const hr
      simpa [R,K,dirichletIndexEnergy,ha'] using h
    have hlen : x-T/2 ≤ T/2 := by linarith only [hx.2]
    have hDnorm : ‖(∫ _t : ℝ in T/2..x, D)‖ ≤ (T/2)*L := by
      rw [intervalIntegral.integral_const,Complex.real_smul,norm_mul,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact mul_le_mul hlen hD (norm_nonneg _) (by linarith only [hT])
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (hR.intervalIntegrable _ _) intervalIntegrable_const]
    exact (norm_add_le _ _).trans (add_le_add hRnorm hDnorm)
  have h := hM T c u H hT hc₁ hc₂ hc₀ g hg hP
  exact h.trans_eq (by ring)

private theorem continuous_xiMellinKernel_critical_pair {c : ℝ}
    (hc₁ : -(1/4 : ℝ) ≤ c) (hc₀ : c ≠ 0) :
    Continuous (fun p : ℝ × ℝ =>
      xiMellinKernel ((1/2 : ℂ)+(p.1 : ℂ)*I) ((c : ℂ)+(p.2 : ℂ)*I)) := by
  let s := fun p : ℝ × ℝ => (1/2 : ℂ)+(p.1 : ℂ)*I
  let w := fun p : ℝ × ℝ => (c : ℂ)+(p.2 : ℂ)*I
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hsr (p : ℝ × ℝ) : (s p).re = 1/2 := by simp [s]
  have hwr (p : ℝ × ℝ) : (w p).re = c := by simp [w]
  have hs₀ (p : ℝ × ℝ) : s p ≠ 0 := by
    intro h
    have h' := hsr p
    norm_num [h] at h'
  have hs₁ (p : ℝ × ℝ) : s p-1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [sub_re,hsr,one_re,zero_re] at h'
    norm_num at h'
  have hw₀ (p : ℝ × ℝ) : w p ≠ 0 := by
    intro h
    exact hc₀ (by rw [← hwr p,h,zero_re])
  have hG {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hf₀ : ∀ p, 0 < (f p).re) :
      Continuous (fun p => Gammaℝ (f p)) :=
    continuous_iff_continuousAt.2 fun p =>
      (gammaReal_analytic_of_re_pos (hf₀ p)).continuousAt.comp hf.continuousAt
  have hspos (p : ℝ × ℝ) : 0 < (s p).re := by rw [hsr]; norm_num
  have hwspos (p : ℝ × ℝ) : 0 < (s p+w p).re := by
    rw [add_re,hsr,hwr]
    linarith only [hc₁]
  have hratio :
      Continuous (fun p => (s p+w p)*(s p+w p-1)/(s p*(s p-1))) :=
    ((hs.add hw).mul ((hs.add hw).sub continuous_const)).div
      (hs.mul (hs.sub continuous_const)) (fun p => mul_ne_zero (hs₀ p) (hs₁ p))
  have hgamma :
      Continuous (fun p => Gammaℝ (s p+w p)/Gammaℝ (s p)) :=
    (hG (hs.add hw) hwspos).div (hG hs hspos) (fun p => Gammaℝ_ne_zero_of_re_pos (hspos p))
  exact (((hratio.pow 2).mul ((hgamma.pow 2).mul (hw.pow 2).cexp)).div hw hw₀)

/-- Fubini transfer for a shifted polynomial against any bounded
continuous factor. A Gaussian bound for each horizontal integral
suffices, including when the factor contains the Gamma phase. -/
theorem xiMellinKernel_contour_transfer {T c B K : ℝ} (hT : 1 ≤ T)
    (hc₁ : -(1/4 : ℝ) ≤ c) (hc₂ : c ≤ 1) (hc₀ : c ≠ 0)
    (P Q : ℝ → ℂ) (hp : Continuous P) (hq : Continuous Q)
    {A D : ℝ} (ha : ∀ t, ‖P t‖ ≤ A) (hd : ∀ t, ‖Q t‖ ≤ D)
    (hmean : ∀ u : ℝ,
      ‖∫ t : ℝ in T/2..T, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*
        (P (t+u)*Q t)‖ ≤ (B/|c|)*T^c*momentGaussian u*K) :
    ‖∫ t : ℝ in T/2..T,
      (∫ u : ℝ, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*P (t+u))*Q t‖ ≤
      (B*(∫ u : ℝ, momentGaussian u)/|c|)*T^c*K := by
  let I₀ := Icc (T/2) T
  let μ := volume.restrict I₀
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ,I₀,Real.volume_Icc]⟩
  have hAB : T/2 ≤ T := by linarith only [hT]
  let F : ℝ × ℝ → ℂ := fun p =>
    xiMellinKernel ((1/2 : ℂ)+(p.1 : ℂ)*I) ((c : ℂ)+(p.2 : ℂ)*I)*(P (p.1+p.2)*Q p.1)
  have hF : Continuous F := (continuous_xiMellinKernel_critical_pair hc₁ hc₀).mul
    ((hp.comp (continuous_fst.add continuous_snd)).mul (hq.comp continuous_fst))
  let R := ((4*(Real.pi*xiMellinConstant)/|c|)*T^c)*(A*D)
  have hA := (norm_nonneg _).trans (ha 0)
  have hD := (norm_nonneg _).trans (hd 0)
  have hR : 0 ≤ R := by
    have hT₀ : 0 ≤ T := by linarith only [hT]
    have hC := xiMellinConstant_pos
    dsimp only [R]
    positivity
  have hFI : Integrable F (μ.prod volume) := by
    have hi : Integrable (fun p : ℝ × ℝ => momentGaussian p.2) (μ.prod volume) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod momentGaussian_integrable
    apply (hi.const_mul R).mono' hF.aestronglyMeasurable
    have hmeas : ∀ᵐ p : ℝ × ℝ ∂(μ.prod volume), p.1 ∈ I₀ := by
      exact (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2 ((ae_restrict_mem measurableSet_Icc).mono
        fun _ ht => Filter.Eventually.of_forall fun _ => ht)
    filter_upwards [hmeas] with p hp
    have hbound := xiMellinKernel_signed_shell_bound p.2 hT hp hc₁ hc₂ hc₀
    simp only [F,norm_mul]
    exact (mul_le_mul hbound (mul_le_mul (ha _) (hd _) (norm_nonneg _) hA)
      (by positivity) ((norm_nonneg _).trans hbound)).trans_eq (by dsimp only [R]; ring)
  have hSwap : (∫ t : ℝ in I₀, ∫ u : ℝ, F (t,u)) =
      ∫ u : ℝ, ∫ t : ℝ in I₀, F (t,u) :=
    integral_integral_swap hFI
  rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc]
  change ‖∫ t in I₀,
    (∫ u : ℝ, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*
      P (t+u))*Q t‖ ≤ _
  have he (t : ℝ) :
      (∫ u : ℝ, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*
        P (t+u))*Q t =
          ∫ u : ℝ, F (t,u) := by simp only [F,← integral_mul_const,mul_assoc]
  simp_rw [he]
  rw [hSwap]
  have hpoint (u : ℝ) : ‖∫ t in I₀, F (t,u)‖ ≤ ((B/|c|)*T^c*K)*momentGaussian u := by
    have h := hmean u
    rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] at h
    exact h.trans_eq (by ring)
  have hi : Integrable (fun u : ℝ => ∫ t in I₀, F (t,u)) := hFI.integral_prod_right
  apply (norm_integral_le_integral_norm _).trans
  have hh := integral_mono_ae hi.norm (momentGaussian_integrable.const_mul ((B/|c|)*T^c*K))
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hh
  exact hh.trans_eq (by ring)

/-- The shifted mixed-polynomial estimate can be integrated on the contour
with no loss relative to its Gaussian majorant. -/
theorem norm_integral_xiMellinKernel_contour_mix_dirichlet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T c : ℝ), 1 ≤ T → -(1/4 : ℝ) ≤ c → c ≤ 1 → c ≠ 0 →
      ∀ (N : ℕ) (a b : ℕ → ℂ) (r : ℝ), 0 < r →
      ‖∫ t : ℝ in T/2..T,
        (∫ u : ℝ, xiMellinKernel ((1/2 : ℂ)+(t : ℂ)*I) ((c : ℂ)+(u : ℂ)*I)*
          dirichletPolynomial N a (t+u))*star (dirichletPolynomial N b t)‖ ≤
        (C/|c|)*T^c*
          (4*(r^2*dirichletIndexEnergy N a+(r⁻¹)^2*dirichletIndexEnergy N b)+
            (T/2)*(∑ n ∈ Finset.Icc 1 N, ‖a n‖*‖b n‖)) := by
  obtain ⟨B,hB,hmean⟩ := norm_integral_xiMellinKernel_mix_dirichlet_le
  let G := ∫ u : ℝ, momentGaussian u
  have hG : 0 < G := momentGaussian_integral_pos
  refine ⟨B*G,by positivity,?_⟩
  intro T c hT hc₁ hc₂ hc₀ N a b r hr
  exact xiMellinKernel_contour_transfer hT hc₁ hc₂ hc₀
    (dirichletPolynomial N a) (fun t => star (dirichletPolynomial N b t))
    (continuous_dirichletPolynomial N a) (continuous_dirichletPolynomial N b).star
    (subsetPolynomial_norm (Finset.Icc 1 N) a)
    (D := ∑ n ∈ Finset.Icc 1 N, ‖b n‖)
    (fun t => by rw [norm_star]; exact subsetPolynomial_norm (Finset.Icc 1 N) b t)
    (fun u => hmean T c u hT hc₁ hc₂ hc₀ N a b r hr)

end Legendre.Zeta
