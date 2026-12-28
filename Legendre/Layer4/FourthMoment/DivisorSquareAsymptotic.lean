/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.SquareScaleCorrection
public import Legendre.Layer4.FourthMoment.HarmonicTupleCorrection
public import Legendre.Layer4.FourthMoment.CoprimeHarmonic

@[expose] public section
namespace Legendre.Density.Moment
open Filter
open scoped Topology

/-- The total weight of nontrivial square scales is at most three quarters.
Hence a uniform error in the square convolution transfers to the underlying sum. -/
theorem harmonicDivisorSquare_transfer (P : ℝ → ℝ) (k : ℕ) {B : ℝ} (hB : 0 < B)
    (h : ∀ x : ℝ, 1 ≤ x →
      |harmonicFactorTuples 4 x -
        ∑ d ∈ Finset.Icc 1 ⌊√x⌋₊, P (x/(d : ℝ)^2)/(d : ℝ)^2| ≤ B*(1+Real.log x)^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicDivisorSquare x-P x| ≤ C*(1+Real.log x)^k := by
  let C := 4*B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have haux : ∀ N : ℕ, ∀ x : ℝ, ⌊x⌋₊ = N → 1 ≤ x →
      |harmonicDivisorSquare x-P x| ≤ C*(1+Real.log x)^k := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro x hxN hx
      let M := ⌊√x⌋₊
      let S := Finset.Icc 1 M
      let R := Finset.Icc 2 M
      let L := Real.log x
      let e := fun d : ℕ =>
        (harmonicDivisorSquare (x/(d : ℝ)^2)-P (x/(d : ℝ)^2))/(d : ℝ)^2
      have hx₀ : 0 < x := zero_lt_one.trans_le hx
      have hL : 0 ≤ L := Real.log_nonneg hx
      have hLg : 0 ≤ 1+L := by linarith only [hL]
      have h1M : 1 ≤ M := (Nat.le_floor_iff (Real.sqrt_nonneg _)).2 (by
        simpa only [Nat.cast_one] using (Real.one_le_sqrt.2 hx))
      have hN : 0 < N := by
        rw [← hxN]
        exact (Nat.le_floor_iff hx₀.le).2 (by simpa using hx)
      have heS : S = insert 1 R := by
        ext d
        simp only [S,R,Finset.mem_insert,Finset.mem_Icc]
        omega
      have hMain : |∑ d ∈ S, e d| ≤ B*(1+L)^k := by
        simp only [e,sub_div,Finset.sum_sub_distrib]
        simpa only [harmonicFactorTuples_four_eq_square_sum hx] using h x hx
      have hPoint (d : ℕ) (hd : d ∈ R) : |e d| ≤ C*(1+L)^k*((d : ℝ)⁻¹)^2 := by
        obtain ⟨hd₂,hdM⟩ := Finset.mem_Icc.mp hd
        have hdR : (d : ℝ) ≤ √x := ((by exact_mod_cast hdM : (d : ℝ) ≤ M)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
        have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have hden : 0 < (d : ℝ)^2 := sq_pos_of_pos hd₀
        have hxden : (d : ℝ)^2 ≤ x := (pow_le_pow_left₀ hd₀.le hdR 2).trans_eq (Real.sq_sqrt hx₀.le)
        let y := x/(d : ℝ)^2
        have hy : 1 ≤ y := (one_le_div hden).2 hxden
        have hfloor : ⌊y⌋₊ < N := by
          dsimp only [y]
          rw [← Nat.cast_pow,Nat.floor_div_natCast,hxN]
          exact Nat.div_lt_self hN (by nlinarith only [hd₂] : 1 < d^2)
        have hyx : y ≤ x := div_le_self hx₀.le (show 1 ≤ (d : ℝ)^2 from
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega)))
        have hlog := Real.log_le_log (zero_lt_one.trans_le hy) hyx
        have hpow : (1+Real.log y)^k ≤ (1+L)^k :=
          pow_le_pow_left₀ (by linarith only [Real.log_nonneg hy]) (add_le_add_right hlog 1) _
        have hh := (ih ⌊y⌋₊ hfloor y rfl hy).trans (mul_le_mul_of_nonneg_left hpow hC.le)
        change |(harmonicDivisorSquare y-P y)/(d : ℝ)^2| ≤ _
        rw [abs_div,abs_of_pos hden,div_eq_mul_inv,← inv_pow]
        exact mul_le_mul_of_nonneg_right hh (by positivity)
      have hTail : |∑ d ∈ R, e d| ≤ C*(1+L)^k*(3/4) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply (Finset.sum_le_sum hPoint).trans
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_square_from_two_le M) (by positivity)
      rw [heS,Finset.sum_insert (by simp [R])] at hMain
      have hfirst : e 1 = harmonicDivisorSquare x-P x := by simp [e]
      rw [← hfirst,show e 1 = (e 1+∑ d ∈ R, e d)-(∑ d ∈ R, e d) by ring]
      have h := abs_sub_le (e 1+∑ d ∈ R, e d) 0 (∑ d ∈ R, e d)
      rw [sub_zero,zero_sub,abs_neg] at h
      exact h.trans ((add_le_add hMain hTail).trans_eq (by dsimp only [C]; ring))
  intro x hx
  exact haux ⌊x⌋₊ x rfl hx

/-- The cubic coefficient of the arithmetic diagonal. -/
noncomputable def divisorSquareCubicCoeff : ℝ :=
  (2*Real.eulerMascheroniConstant/3 + 8*(4*Real.pi^2)⁻¹*squareLogMoment)/(Real.pi^2/6)

/-- Two logarithmic terms for the harmonic divisor-square sum at every real cutoff. -/
theorem abs_harmonicDivisorSquare_sub_two_terms :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicDivisorSquare x-((Real.log x)^4/(4*Real.pi^2) +
        divisorSquareCubicCoeff*(Real.log x)^3)| ≤ C*(1+Real.log x)^2 := by
  let a : ℝ := (4*Real.pi^2)⁻¹
  let b := divisorSquareCubicCoeff
  obtain ⟨A,hA,hT⟩ := abs_harmonicFactorTuples_four_sub_two_terms
  obtain ⟨B,hB,hS⟩ := abs_square_scaled_two_terms a b
  apply harmonicDivisorSquare_transfer _ 2 (show 0 < A+B by positivity)
  intro x hx
  have ha : a*(Real.pi^2/6) = 1/24 := by
    unfold a
    field_simp
    ring
  have hb : b*(Real.pi^2/6) = 2*Real.eulerMascheroniConstant/3 + 8*a*squareLogMoment :=
    div_mul_cancel₀ _ (by positivity)
  have he (L : ℝ) : (a*L^4+b*L^3)*(Real.pi^2/6)-8*a*L^3*squareLogMoment =
      L^4/24+(2*Real.eulerMascheroniConstant/3)*L^3 := by
    linear_combination L^4*ha + L^3*hb
  have hs := hS x hx
  rw [he,abs_sub_comm] at hs
  have h := (abs_sub_le _ _ _).trans (add_le_add (hT x hx) hs)
  rw [add_mul]
  apply le_trans _ (add_le_add (le_refl (A*(1+Real.log x)^2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hx)
      (show Real.log x ≤ 1+Real.log x by linarith) 2) hB))
  simpa only [a,b,div_eq_mul_inv,mul_comm _ ((4*Real.pi^2)⁻¹)] using h

/-- The harmonic divisor-square sum has leading coefficient 1/(4π²),
with at most three logarithms in the remainder. -/
theorem abs_harmonicDivisorSquare_sub_log_main_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicDivisorSquare x-(Real.log x)^4/(4*Real.pi^2)| ≤ C*(1+Real.log x)^3 := by
  obtain ⟨C,hC,h⟩ := abs_harmonicDivisorSquare_sub_two_terms
  refine ⟨C+|divisorSquareCubicCoeff|,by positivity,fun x hx => ?_⟩
  have hl := Real.log_nonneg hx
  have ht := h x hx
  rw [← sub_sub] at ht
  rw [← sub_zero (harmonicDivisorSquare x - (Real.log x)^4/(4*Real.pi^2))]
  apply (abs_sub_le _ (divisorSquareCubicCoeff*(Real.log x)^3) 0).trans
  rw [sub_zero,abs_mul,abs_of_nonneg (pow_nonneg hl _),add_mul]
  exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+Real.log x) (by decide : 2 ≤ 3)) hC.le))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (by linarith) 3) (abs_nonneg _))

/-- Normalizing by four logarithms leaves the divisor energy coefficient. -/
theorem harmonicDivisorSquare_tendsto_log_four :
    Tendsto (fun x : ℝ => harmonicDivisorSquare x/(Real.log x)^4) atTop
      (𝓝 (1/(4*Real.pi^2))) := by
  obtain ⟨C,hC,h⟩ := abs_harmonicDivisorSquare_sub_log_main_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ => (8*C)*(Real.log x)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (tendsto_const_nhds (x := 8*C)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_atTop.1 Real.tendsto_log_atTop) 1] with x hx hlog
  have hl : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hp : 0 < (Real.log x)^4 := pow_pos hl _
  rw [Real.norm_eq_abs]
  have he : harmonicDivisorSquare x/(Real.log x)^4 - 1/(4*Real.pi^2) =
      (harmonicDivisorSquare x-(Real.log x)^4/(4*Real.pi^2))/(Real.log x)^4 := by
    field_simp [hp.ne',Real.pi_pos.ne']
  rw [he,abs_div,abs_of_pos hp]
  apply (div_le_div_of_nonneg_right (h x hx) hp.le).trans
  have hpow : (1+Real.log x)^3 ≤ (2*Real.log x)^3 := pow_le_pow_left₀
    (by linarith only [hlog]) (by linarith only [hlog]) _
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hp.le).trans_eq
  field_simp [hl.ne']
  ring

end Legendre.Density.Moment
