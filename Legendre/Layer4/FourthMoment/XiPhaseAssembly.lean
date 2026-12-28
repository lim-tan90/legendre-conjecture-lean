/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiPhaseLowBlocks
public import Legendre.Layer4.FourthMoment.XiPhaseHighBlocks
public import Legendre.Layer4.FourthMoment.XiSquareMixedLimit

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment Filter

/-- The full reflected mixed integral has a cubic-log bound. Each dyadic
contour block has its own low-frequency cutoff. Only the complementary
critical coefficients are estimated by their mean square. -/
theorem norm_integral_xiSmoothed_mul_phase_polynomial_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      10*T ≤ (N : ℝ) → (N : ℝ) ≤ 16*T →
      (∀ t ∈ Icc (T/2) T, 1+Real.log N+Real.log M ≤ xiCriticalFrequency t) →
      ‖∫ t : ℝ in T/2..T, xiCriticalPhase t*
          xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)*xiCriticalPolynomial M t‖ ≤
        C*(N : ℝ)*(1+Real.log N)^3 := by
  obtain ⟨C,hC,hLow⟩ := norm_integral_xiPhase_low_block_le
  obtain ⟨W,hW,hW₀,hHigh⟩ := norm_integral_xiPhase_high_block_le
  let V := fun k : ℕ => C*((k+1 : ℝ)/(2 : ℝ)^k)
  have hV : Summable V := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)
    have h₀ := summable_geometric_of_abs_lt_one (by norm_num : |(2 : ℝ)⁻¹| < 1)
    convert (h.add h₀).mul_left C using 1
    funext k
    simp only [V,pow_one,inv_pow,div_eq_mul_inv,add_mul,one_mul]
  let U := fun j => V (j+1)+W j
  have hU : Summable U := ((summable_nat_add_iff 1).mpr hV).add hW
  have hu (j : ℕ) : 0 ≤ U j := add_nonneg (by dsimp [V]; positivity) (hW₀ j)
  have hv : 0 < V 0 := by simp [V,hC]
  refine ⟨V 0+∑' j, U j,add_pos_of_pos_of_nonneg hv (tsum_nonneg hu),?_⟩
  intro M N T hT hM hMT hlo hhi hgap
  let L := 1+Real.log N
  let E := (N : ℝ)*L^3
  let Q := fun (m : ℕ) (t : ℝ) => xiCriticalPhase t*xiCriticalPolynomial m t
  let F := fun (S : Finset ℕ) (t : ℝ) => ∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n
  let S := fun j : ℕ => Finset.Ioc (2^j*N) (2^(j+1)*N)
  let A := Finset.Icc 1 N
  let K := fun j : ℕ => M/2^(6*(j+1))
  have hTN : T ≤ (N : ℝ) := by linarith only [hT,hlo]
  have hN : 1 ≤ N := by exact_mod_cast hT.trans hTN
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (hT.trans hTN))
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hL) _)
  have hθ := continuous_iff_continuousAt.2 (fun t => (xiCriticalPhase_hasDerivAt t).continuousAt)
  have hQ (m : ℕ) : Continuous (Q m) := hθ.mul (subsetPolynomial_continuous _ _)
  have hsub : uIcc (T/2) T ⊆ Icc (-T) T := by
    rw [uIcc_of_le (by linarith : T/2 ≤ T)]
    exact fun t h => ⟨by linarith only [h.1,hT],h.2⟩
  have hF (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n) :
      ContinuousOn (F s) (uIcc (T/2) T) := (xiFiniteSquare_continuousOn s hs T hT).mono hsub
  have hS (j : ℕ) : S j ⊆ Finset.Icc 1 (2^(j+1)*N) := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2⟩
  have hFS (j : ℕ) : ContinuousOn (F (S j)) (uIcc (T/2) T) :=
    hF _ (fun n hn => (Finset.mem_Icc.mp (hS j hn)).1)
  have hlow (k : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 (2^k*N)) :
      ‖∫ t : ℝ in T/2..T, F s t*Q (M/2^(6*k)) t‖ ≤ V k*E := by
    apply (hLow M N T hT hM hMT hTN hhi hgap k s hs).trans
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 2 ≤ 3))
      (show 0 ≤ V k*N by dsimp [V]; positivity)
    apply le_trans _
      (h.trans_eq (by dsimp only [E]; ring))
    exact le_of_eq (by dsimp only [V,L]; ring)
  have hHead : ‖∫ t : ℝ in T/2..T, F A t*Q M t‖ ≤ V 0*E := by
    simpa only [Nat.mul_zero,pow_zero,Nat.div_one] using hlow 0 A (by simp [A])
  have hBlock (j : ℕ) : ‖∫ t : ℝ in T/2..T, F (S j) t*Q M t‖ ≤ U j*E := by
    let R := fun t => xiCriticalPhase t*(xiCriticalPolynomial M t-xiCriticalPolynomial (K j) t)
    have hR : Continuous R := hθ.mul ((subsetPolynomial_continuous _ _).sub
      (subsetPolynomial_continuous _ _))
    have he (t : ℝ) : F (S j) t*Q M t =
        F (S j) t*Q (K j) t+F (S j) t*R t := by dsimp only [Q,R]; ring
    have hi : IntervalIntegrable (fun t => F (S j) t*Q (K j) t) volume (T/2) T :=
      ((hFS j).mul (hQ _).continuousOn).intervalIntegrable
    have hr : IntervalIntegrable (fun t => F (S j) t*R t) volume (T/2) T :=
      ((hFS j).mul hR.continuousOn).intervalIntegrable
    simp_rw [he]
    rw [intervalIntegral.integral_add hi hr]
    apply (norm_add_le _ _).trans
    exact (add_le_add (hlow (j+1) (S j) (hS j)) (hHigh M N T hT hMT hlo j)).trans_eq
      (by dsimp only [U,E,L]; ring)
  have hi (j : ℕ) : IntervalIntegrable (fun t => F (S j) t*Q M t) volume (T/2) T :=
    ((hFS j).mul (hQ M).continuousOn).intervalIntegrable
  have hA : IntervalIntegrable (fun t => F A t*Q M t) volume (T/2) T :=
    ((hF A (fun _ hn => (Finset.mem_Icc.mp hn).1)).mul (hQ M).continuousOn).intervalIntegrable
  have hFinite (J : ℕ) :
      ‖∫ t : ℝ in T/2..T, F (Finset.Icc 1 (2^J*N)) t*Q M t‖ ≤ (V 0+∑' j, U j)*E := by
    have he (t : ℝ) : F (Finset.Icc 1 (2^J*N)) t*Q M t =
        F A t*Q M t+∑ j ∈ Finset.range J, F (S j) t*Q M t := by
      dsimp only [F,A,S]
      rw [moment_dyadic_partition N J hN,add_mul,← Finset.sum_mul]
    have hj : IntervalIntegrable (fun t => ∑ j ∈ Finset.range J, F (S j) t*Q M t)
        volume (T/2) T :=
      (continuousOn_finsetSum _ fun j _ => (hFS j).mul (hQ M).continuousOn).intervalIntegrable
    simp_rw [he]
    rw [intervalIntegral.integral_add hA hj,
      intervalIntegral.integral_finsetSum (fun j _ => hi j),add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add hHead
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun j _ => hBlock j)).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hU.sum_le_tsum _ (fun j _ => hu j)) hE
  have he (t : ℝ) : xiCriticalPhase t*xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)*
      xiCriticalPolynomial M t = xiSmoothedZetaSquare ((1/2 : ℂ)+(t : ℂ)*I)*Q M t := by
    dsimp only [Q]; ring
  simp_rw [he]
  apply (le_of_tendsto (tendsto_integral_xiSquare_partial_mul T hT N hN (Q M) (hQ M)).norm
    (Eventually.of_forall hFinite)).trans_eq
  dsimp only [E,L]
  ring

end Legendre.Zeta
