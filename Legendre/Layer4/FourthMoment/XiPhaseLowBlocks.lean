/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.XiPhaseFinite

@[expose] public section
namespace Legendre.Zeta

open Complex MeasureTheory Set Density Density.Moment

/-- Shrink the critical cutoff six times per doubling of the contour
length. The product of the lengths then saves at least four powers
of the dyadic scale, even before oscillatory cancellation. -/
theorem xiPhase_rectangle_size (M N k : ℕ) (hMN : M ≤ N) :
    let H := 2^k*N
    let K := M/2^(6*k)
    H*K ≤ N*M ∧ √(H : ℝ)*√(K : ℝ) ≤ (N : ℝ)/((2 : ℝ)^k)^2 := by
  let q : ℕ := 2^k
  let K := M/2^(6*k)
  have hq : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  have hK : q^6*K ≤ M := by
    dsimp only [q,K]
    rw [← pow_mul,Nat.mul_comm k 6]
    exact Nat.mul_div_le _ _
  have h₁ : q*K ≤ M := (Nat.mul_le_mul_right K (le_self_pow₀ hq (by decide : 6 ≠ 0))).trans hK
  have h₂ : q^5*K ≤ N :=
    (Nat.mul_le_mul_right K (pow_le_pow_right₀ hq (by decide : 5 ≤ 6))).trans (hK.trans hMN)
  constructor
  · change q*N*K ≤ N*M
    rw [mul_comm q,mul_assoc]
    exact Nat.mul_le_mul_left N h₁
  · change √((q*N : ℕ) : ℝ)*√(K : ℝ) ≤ (N : ℝ)/((2 : ℝ)^k)^2
    rw [← Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have h₂R : (q : ℝ)^5*K ≤ N := by exact_mod_cast h₂
    rw [Nat.cast_mul,show (2 : ℝ)^k = (q : ℝ) by simp [q],div_pow,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : (q : ℝ)*N*K*((q : ℝ)^2)^2 = N*((q : ℝ)^5*K)))
      ((mul_le_mul_of_nonneg_left h₂R (Nat.cast_nonneg N)).trans_eq (sq _).symm)

/-- The low frequencies of a dyadic contour block have summable
correlations. The case k = 0 also covers the entire initial head. -/
theorem norm_integral_xiPhase_low_block_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (T : ℝ), 1 ≤ T → 1 ≤ M → (M : ℝ) ≤ T →
      T ≤ (N : ℝ) → (N : ℝ) ≤ 16*T →
      (∀ t ∈ Icc (T/2) T, 1+Real.log N+Real.log M ≤ xiCriticalFrequency t) →
      ∀ (k : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2^k*N) →
      ‖∫ t : ℝ in T/2..T,
        (∑ n ∈ S, xiSquareIntegralTerm ((1/2 : ℂ)+(t : ℂ)*I) n)*
          (xiCriticalPhase t*xiCriticalPolynomial (M/2^(6*k)) t)‖ ≤
        C*(N : ℝ)*(1+Real.log N)^2*((k+1 : ℝ)/2^k) := by
  obtain ⟨C,hC,h⟩ := norm_integral_xiFinite_mul_phase_polynomial_le
  refine ⟨64*C,by positivity,?_⟩
  intro M N T hT hM hMT hTN hNhi hgap k S hS
  let H := 2^k*N
  let K := M/2^(6*k)
  let L := 1+Real.log N
  let q := (2 : ℝ)^k
  have hMN : M ≤ N := by exact_mod_cast hMT.trans hTN
  have hN : (1 : ℝ) ≤ N := hT.trans hTN
  have hNp := zero_lt_one.trans_le hN
  have hNH : N ≤ H := Nat.le_mul_of_pos_left N (by positivity : 0 < (2 : ℕ)^k)
  have hHp : T ≤ (H : ℝ) := hTN.trans (by exact_mod_cast hNH)
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hN]
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨hs,hroot⟩ := xiPhase_rectangle_size M N k hMN
  have hfreq (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ Finset.Icc 1 K)
      (t : ℝ) (ht : t ∈ Icc (T/2) T) :
      1+Real.log n+Real.log m ≤ xiCriticalFrequency t := by
    have hn' := Finset.mem_Icc.mp (hS hn)
    have hm' := Finset.mem_Icc.mp hm
    have hnm : n*m ≤ N*M := (Nat.mul_le_mul hn'.2 hm'.2).trans hs
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn'.1
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm'.1
    have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
    have he := Real.log_le_log (mul_pos hn₀ hm₀) (show (n : ℝ)*m ≤ (N : ℝ)*M by exact_mod_cast hnm)
    rw [Real.log_mul hn₀.ne' hm₀.ne',Real.log_mul hNp.ne' hM₀.ne'] at he
    linarith only [he,hgap t ht]
  apply (h H K T hT hHp S hS hfreq).trans
  have hHr : (H : ℝ) = q*N := by simp [H,q]
  have hr : (H : ℝ)/T ≤ q*16 := by
    rw [hHr,div_le_iff₀ (zero_lt_one.trans_le hT),mul_assoc]
    exact mul_le_mul_of_nonneg_left hNhi hq.le
  have hLH : 1+Real.log H ≤ (k+1 : ℝ)*L := by
    rw [hHr,Real.log_mul hq.ne' hNp.ne']
    dsimp only [q,L]
    rw [Real.log_pow]
    have h₂ : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.log_nonneg hN)]
  have hLK : 0 ≤ 1+Real.log K ∧ 1+Real.log K ≤ L := by
    by_cases hk : K = 0
    · simp [hk,L,Real.log_nonneg hN]
    have hk' : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    exact ⟨by linarith only [Real.log_nonneg hk'],add_le_add_right
      (Real.log_le_log (zero_lt_one.trans_le hk') (by exact_mod_cast (Nat.div_le_self M _).trans hMN)) 1⟩
  have h₁ : 0 ≤ 1+Real.log H := by linarith only [Real.log_nonneg (hT.trans hHp)]
  calc
    _ = 4*C*((H : ℝ)/T)*(√(H : ℝ)*√(K : ℝ))*((1+Real.log H)*(1+Real.log K)) := by ring
    _ ≤ 4*C*(q*16)*((N : ℝ)/q^2)*(((k : ℝ)+1)*L*L) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hroot
        (by positivity) (by positivity)) (mul_le_mul hLH hLK.2 hLK.1 (by positivity))
        (mul_nonneg h₁ hLK.1) (by positivity)
    _ = _ := by
      change _ = 64*C*(N : ℝ)*L^2*((k+1 : ℝ)/q)
      field_simp
      ring

end Legendre.Zeta
