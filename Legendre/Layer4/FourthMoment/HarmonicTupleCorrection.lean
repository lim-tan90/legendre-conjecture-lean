/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.HarmonicEulerCorrection
public import Legendre.Layer4.FourthMoment.HarmonicFactorTuples

@[expose] public section
namespace Legendre.Density.Moment
open Real

private theorem tuple_step {x a b E : ℝ} (hx : 1 ≤ x) (k : ℕ) (F : ℝ → ℝ)
    (he : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(F (x/n) -
      (a*log (x/n)^(k+1) + b*log (x/n)^k))/n|) ≤ E) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F (x/n)/n) -
      (a/((k : ℝ)+2)*log x^(k+2) +
        (a*eulerMascheroniConstant + b/((k : ℝ)+1))*log x^(k+1))| ≤
      E + (|a| *(2*((k : ℝ)+1))+|b|)*log x^k := by
  have hr := (Finset.abs_sum_le_sum_abs _ _).trans he
  simp only [sub_div,add_div,mul_div_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum] at hr
  have ha := mul_le_mul_of_nonneg_left (abs_inverse_log_sum_sub_two_terms hx k) (abs_nonneg a)
  have hb := mul_le_mul_of_nonneg_left (abs_inverse_log_sum_sub_main_le hx k) (abs_nonneg b)
  rw [← abs_mul] at ha hb
  push_cast at hb
  have h := (abs_add_le _ _).trans (add_le_add hr ((abs_add_le _ _).trans (add_le_add ha hb)))
  convert h using 1
  · congr 1
    ring
  · ring

private theorem tuple_index {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
    (0 : ℝ) < n ∧ 1 ≤ x/n ∧ x/n ≤ x := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast h₁
  have hp := zero_lt_one.trans_le h
  exact ⟨hp,(one_le_div hp).2 ((Nat.le_floor_iff (zero_le_one.trans hx)).1 h₂),
    div_le_self (zero_le_one.trans hx) h⟩

private theorem tuple_two {x : ℝ} (hx : 1 ≤ x) :
    |harmonicFactorTuples 2 x - (1/2*log x^2 + (2*eulerMascheroniConstant)*log x^1)| ≤
      4 + |eulerMascheroniConstant| := by
  have h := tuple_step (a := 1) (b := eulerMascheroniConstant) (E := 2) hx 0
    (harmonicFactorTuples 1)
  have he : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      |(harmonicFactorTuples 1 (x/n) - (log (x/n) + eulerMascheroniConstant))/n|) ≤ 2 := by
    apply (Finset.sum_le_sum (g := fun _ => 2/x) ?_).trans
    · rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le hx)]
      linarith [Nat.floor_le (zero_le_one.trans hx)]
    intro n hn
    obtain ⟨hp,hy,_⟩ := tuple_index hx hn
    rw [abs_div,abs_of_pos hp]
    have h1 : harmonicFactorTuples 1 (x/n) = ∑ j ∈ Finset.Icc 1 ⌊x/n⌋₊, (j : ℝ)⁻¹ := by
      simp [harmonicFactorTuples]
    rw [h1]
    apply (div_le_div_of_nonneg_right (abs_harmonic_floor_sub_log_gamma hy) hp.le).trans_eq
    field_simp
  norm_num at h
  convert h he using 1
  · change |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, harmonicFactorTuples 1 (x/n)/n) - _| = _
    congr 1
    ring
  · ring

private theorem tuple_lift (k : ℕ) {a b : ℝ}
    (ih : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicFactorTuples (k+2) x - (a*log x^(k+2) + b*log x^(k+1))| ≤
        C*(1+log x)^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicFactorTuples (k+3) x - (a/((k : ℝ)+3)*log x^(k+3) +
        (a*eulerMascheroniConstant + b/((k : ℝ)+2))*log x^(k+2))| ≤
        C*(1+log x)^(k+1) := by
  obtain ⟨C,hC,hi⟩ := ih
  let B := |a| * (2*(((k+1 : ℕ) : ℝ)+1))+|b|
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨C+B,by positivity,fun x hx => ?_⟩
  have hl := log_nonneg hx
  have he : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(harmonicFactorTuples (k+2) (x/n) -
      (a*log (x/n)^(k+2) + b*log (x/n)^(k+1)))/n|) ≤ C*(1+log x)^(k+1) := by
    apply (Finset.sum_le_sum (g := fun n : ℕ => C*(1+log x)^k*(n : ℝ)⁻¹) ?_).trans
    · rw [← Finset.mul_sum,pow_succ,← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := abs_inverse_log_sum_sub_main_le hx 0
      norm_num at h
      linarith [(abs_le.mp h).2]
    intro n hn
    obtain ⟨hp,hy,hyx⟩ := tuple_index hx hn
    rw [abs_div,abs_of_pos hp,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (hi _ hy).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [log_nonneg hy])
      (add_le_add_right (log_le_log (zero_lt_one.trans_le hy) hyx) 1) k) hC.le
  have h := tuple_step hx (k+1) (harmonicFactorTuples (k+2)) he
  have h' := h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl (show log x ≤ 1+log x by linarith) (k+1)) hb))
  rw [← add_mul] at h'
  push_cast at h'
  rw [show (k : ℝ)+1+2 = k+3 by ring,show (k : ℝ)+1+1 = k+2 by ring] at h'
  unfold B
  push_cast
  rw [show (k : ℝ)+1+1 = k+2 by ring]
  exact h'

/-- The first two logarithmic coefficients of the four-factor harmonic sum. -/
theorem abs_harmonicFactorTuples_four_sub_two_terms :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicFactorTuples 4 x -
        (log x^4/24 + (2*eulerMascheroniConstant/3)*log x^3)| ≤ C*(1+log x)^2 := by
  have h := tuple_lift 0 (a := 1/2) (b := 2*eulerMascheroniConstant)
    ⟨4+|eulerMascheroniConstant|,by positivity,fun x hx => by simpa using tuple_two hx⟩
  obtain ⟨C,hC,h4⟩ := tuple_lift 1 h
  refine ⟨C,hC,fun x hx => ?_⟩
  convert h4 x hx using 1
  congr 1
  push_cast
  ring

end Legendre.Density.Moment
