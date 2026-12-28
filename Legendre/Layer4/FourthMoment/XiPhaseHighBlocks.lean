/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiPhaseDyadicEnergy

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment Filter

/-- A weighted product inequality keeps the block decay in both terms. -/
theorem norm_integral_xiPhase_mul_le_of_energy {A B r : ℝ} (hAB : A ≤ B) (hr : 0 < r)
    {F P : ℝ → ℂ} (hf : ContinuousOn F (Icc A B)) (hp : Continuous P) :
    ‖∫ t : ℝ in A..B, F t*(xiCriticalPhase t*P t)‖ ≤
      r⁻¹*(∫ t in Icc A B, ‖F t‖^2)+r*(∫ t in Icc A B, ‖P t‖^2) := by
  have h₁ : IntegrableOn (fun t => r⁻¹*‖F t‖^2) (Icc A B) :=
    (hf.norm.pow 2).integrableOn_Icc.const_mul _
  have h₂ : IntegrableOn (fun t => r*‖P t‖^2) (Icc A B) :=
    (hp.norm.pow 2).continuousOn.integrableOn_Icc.const_mul _
  rw [intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  apply norm_integral_le_of_norm_le (h₁.add h₂)
  filter_upwards with t
  rw [norm_mul,norm_mul,norm_xiCriticalPhase,one_mul]
  change ‖F t‖*‖P t‖ ≤ r⁻¹*‖F t‖^2+r*‖P t‖^2
  rw [← div_eq_inv_mul]
  field_simp
  nlinarith only [sq_nonneg (‖F t‖-r*‖P t‖),sq_nonneg ‖F t‖,sq_nonneg (r*‖P t‖)]

/-- No frequency gap is needed for the top critical blocks. Their
linear energy cost is absorbed by geometric decay on the contour. -/
theorem norm_integral_xiPhase_high_block_le :
    ∃ W : ℕ → ℝ, Summable W ∧ (∀ j, 0 ≤ W j) ∧
      ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → (M : ℝ) ≤ T → 10*T ≤ (N : ℝ) → ∀ j : ℕ,
      ‖∫ t : ℝ in T/2..T,
        (∑ n ∈ Finset.Ioc (2^j*N) (2^(j+1)*N), xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)*
          (xiCriticalPhase t*(xiCriticalPolynomial M t-
            xiCriticalPolynomial (M/2^(6*(j+1))) t))‖ ≤
        W j*(N : ℝ)*(1+Real.log N)^3 := by
  obtain ⟨C,hC,hMean⟩ := xiFiniteSquare_dyadic_mean
  let D := (1+2*Real.pi)*12
  let W := fun j : ℕ => 2*C*((j+2 : ℝ)^3*(2/3 : ℝ)^j)+D*((j+1 : ℝ)*(3/4 : ℝ)^j)
  have hd : 0 < D := by dsimp [D]; positivity
  have hw : Summable W := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(3/4 : ℝ)‖ < 1)
    have h₀ := summable_geometric_of_abs_lt_one (by norm_num : |(3/4 : ℝ)| < 1)
    apply (moment_block_energy_summable.mul_left (2*C)).add
    apply Summable.mul_left
    simpa only [pow_one,add_mul,one_mul] using h.add h₀
  refine ⟨W,hw,fun j => by dsimp [W]; positivity,?_⟩
  intro M N T hT hMT hNlo j
  let S := Finset.Ioc (2^j*N) (2^(j+1)*N)
  let F := fun t : ℝ => ∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let k := 6*(j+1)
  let P := fun t => xiCriticalPolynomial M t-xiCriticalPolynomial (M/2^k) t
  let r := (3/4 : ℝ)^j
  let L := 1+Real.log N
  have hr : 0 < r := by dsimp [r]; positivity
  have hTN : T ≤ (N : ℝ) := by linarith only [hT,hNlo]
  have hN : 1 ≤ N := by exact_mod_cast hT.trans hTN
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg (hT.trans hTN)]
  have hsub : Icc (T/2) T ⊆ Icc (-T) T := fun t ht => ⟨by linarith only [ht.1,hT],ht.2⟩
  have hf : ContinuousOn F (Icc (-T) T) :=
    xiFiniteSquare_continuousOn S (fun n hn => Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1) T hT
  have hp : Continuous P := (subsetPolynomial_continuous _ _).sub (subsetPolynomial_continuous _ _)
  have hF : (∫ t in Icc (T/2) T, ‖F t‖^2) ≤ C*(2*N)*L^3*(j+2 : ℝ)^3/(2 : ℝ)^j := by
    apply (setIntegral_mono_set (hf.norm.pow 2).integrableOn_Icc
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)).trans
    apply (hMean N hN T hT hNlo j).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hTN]) hC.le)
        (pow_nonneg hL 3)) (by positivity)) (by positivity)
  have hP : (∫ t in Icc (T/2) T, ‖P t‖^2) ≤ (1+2*Real.pi)*N*(2*(k : ℝ)*L^3) := by
    apply (xiCriticalPolynomial_top_blocks_mean_le M k T hT hMT).trans
    have hl : (1+Real.log T)^3 ≤ L^3 := pow_le_pow_left₀
      (by linarith only [Real.log_nonneg hT])
      (add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hT) hTN) 1) _
    have h₀ : 0 ≤ 1+Real.log T := by linarith only [Real.log_nonneg hT]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hTN (by positivity))
      (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) (by positivity)
  apply (norm_integral_xiPhase_mul_le_of_energy (by linarith only [hT]) hr (hf.mono hsub) hp).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hr.le))
    (mul_le_mul_of_nonneg_left hP hr.le)).trans_eq
  have he : r⁻¹/(2 : ℝ)^j = (2/3 : ℝ)^j := by
    dsimp only [r]
    rw [← inv_pow,← div_pow]
    norm_num
  dsimp only [W,D,k,L]
  rw [← he]
  push_cast
  change _ = (2*C*((j+2 : ℝ)^3*(r⁻¹/(2 : ℝ)^j))+
    (1+2*Real.pi)*12*((j+1 : ℝ)*r))*(N : ℝ)*(1+Real.log N)^3
  ring

end Legendre.Zeta
