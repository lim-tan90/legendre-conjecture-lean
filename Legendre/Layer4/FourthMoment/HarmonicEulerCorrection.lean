/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.HarmonicLogIntegral
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.AbelSummation

@[expose] public section
namespace Legendre.Density.Moment
open MeasureTheory Set Real

/-- The Euler constant correction, uniformly for real cutoffs including the fractional part. -/
theorem abs_harmonic_floor_sub_log_gamma {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹) - (log x + eulerMascheroniConstant)| ≤ 2/x := by
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff _).2 hx
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le h
  have hx' := zero_lt_one.trans_le hx
  have hl : (N : ℝ) ≤ x := Nat.floor_le hx'.le
  have hu : x < (N : ℝ)+1 := Nat.lt_floor_add_one x
  have hg := eulerMascheroniSeq_lt_eulerMascheroniConstant N
  have hg' := eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  simp only [eulerMascheroniSeq,eulerMascheroniSeq',ite_eq_right (show N ≠ 0 by omega),
    harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hg hg'
  have he : log ((N : ℝ)+1) - log N ≤ 2/x := by
    rw [← log_div (by positivity) hp.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [add_div, div_self hp.ne',add_sub_cancel_left]
    exact (div_le_div_iff₀ hp hx').2 (by linarith)
  change |(∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) - _| ≤ _
  exact abs_le.mpr ⟨by linarith [log_le_log hx' hu.le], by linarith [log_le_log hp hl]⟩

private theorem log_kernel_deriv {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (k : ℕ) :
    HasDerivAt (fun u => log (x/u)^(k+1)) (-(((k : ℝ)+1)*log (x/t)^k/t)) t := by
  have h : HasDerivAt (fun u => log (x/u)) (-t⁻¹) t := by
    have hd := (hasDerivAt_const t (log x)).sub (hasDerivAt_log ht.ne')
    simp only [zero_sub] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds ht.ne'] with u hu
    exact log_div hx.ne' hu
  convert h.pow (k+1) using 1
  push_cast
  ring

private theorem log_kernel_main {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    (∫ t in (1 : ℝ)..x, (((k : ℝ)+1)*log (x/t)^k/t)*(log t+eulerMascheroniConstant)) =
      log x^(k+2)/((k : ℝ)+2) + eulerMascheroniConstant*log x^(k+1) := by
  let F := fun t : ℝ => -((log t+eulerMascheroniConstant)*log (x/t)^(k+1))
    - log (x/t)^(k+2)/((k : ℝ)+2)
  have hp := zero_lt_one.trans_le hx
  have hn (t : ℝ) (ht : t ∈ uIcc 1 x) : 0 < t :=
    zero_lt_one.trans_le ((uIcc_of_le hx ▸ ht : t ∈ Icc 1 x).1)
  have hd (t : ℝ) (ht : t ∈ uIcc 1 x) :
      HasDerivAt F ((((k : ℝ)+1)*log (x/t)^k/t)*(log t+eulerMascheroniConstant)) t := by
    have ht' := hn t ht
    have h := (((hasDerivAt_log ht'.ne').add_const eulerMascheroniConstant).mul
      (log_kernel_deriv hp ht' k)).neg.sub ((log_kernel_deriv hp ht' (k+1)).div_const
        ((k : ℝ)+2))
    convert h using 1
    push_cast
    field_simp
    ring
  have hc : ContinuousOn (fun t : ℝ => (((k : ℝ)+1)*log (x/t)^k/t)*(log t+eulerMascheroniConstant))
      (uIcc 1 x) := by
    have ne := fun t ht => (hn t ht).ne'
    exact ((continuousOn_const.mul (((continuousOn_const.div continuousOn_id ne).log
      (fun t ht => div_ne_zero hp.ne' (ne t ht))).pow k)).div continuousOn_id ne).mul
        ((continuousOn_id.log ne).add continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [F,hp.ne']

private theorem integral_error_le {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 1 x)
    (he : ∀ t ∈ Icc 1 x, |f t| ≤ C/t^2) :
    |∫ t in (1 : ℝ)..x, f t| ≤ C := by
  have hn (t : ℝ) (ht : t ∈ uIcc 1 x) : t ≠ 0 :=
    (zero_lt_one.trans_le ((uIcc_of_le hx ▸ ht : t ∈ Icc 1 x).1)).ne'
  have hc : ContinuousOn (fun t : ℝ => C/t^2) (uIcc 1 x) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hn t ht))
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hx).trans
  apply (intervalIntegral.integral_mono_on hx hi.norm hc.intervalIntegrable
    (fun t ht => by simpa only [Real.norm_eq_abs] using he t ht)).trans
  have hh := integral_zpow (a := 1) (b := x) (n := -2)
    (.inr ⟨by norm_num, fun h => hn 0 h rfl⟩)
  norm_num at hh
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  apply mul_le_of_le_one_right hC
  rw [hh]
  linarith [inv_nonneg.mpr (zero_le_one.trans hx)]

private theorem sum_harmonic_zero (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 0 N, f n * (n : ℝ)⁻¹) =
      ∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ) := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
  simp [div_eq_mul_inv, ← Finset.Icc_add_one_left_eq_Ioc]

/-- Abel summation keeps the Euler correction in a logarithmically weighted harmonic sum. -/
theorem abs_inverse_log_sum_sub_two_terms {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, log (x/n)^(k+1)/n) -
      (log x^(k+2)/((k : ℝ)+2) + eulerMascheroniConstant*log x^(k+1))| ≤
      2*((k : ℝ)+1)*log x^k := by
  let f := fun t : ℝ => log (x/t)^(k+1)
  let g := fun t : ℝ => ((k : ℝ)+1)*log (x/t)^k/t
  let c := fun n : ℕ => (n : ℝ)⁻¹
  let S := fun t : ℝ => ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n
  let A := fun t : ℝ => log t + eulerMascheroniConstant
  have hp := zero_lt_one.trans_le hx
  have hn (t : ℝ) (ht : t ∈ Icc (1 : ℝ) x) := zero_lt_one.trans_le ht.1
  have ne := fun t ht => (hn t ht).ne'
  have hd (t : ℝ) (ht : t ∈ Icc (1 : ℝ) x) : HasDerivAt f (-g t) t :=
    log_kernel_deriv hp (hn t ht) k
  have hg : ContinuousOn g (Icc 1 x) :=
    (continuousOn_const.mul (((continuousOn_const.div continuousOn_id ne).log
      (fun t ht => div_ne_zero hp.ne' (ne t ht))).pow k)).div continuousOn_id ne
  have hi : IntegrableOn (deriv f) (Icc 1 x) :=
    hg.neg.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have h := sum_mul_eq_sub_integral_mul₀ c (by simp [c]) x
    (fun t ht => (hd t ht).differentiableAt) hi
  have h1 : IntervalIntegrable (fun t => g t*S t) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
      (integrableOn_mul_sum_Icc (m := 0) c zero_le_one hg.integrableOn_Icc)
  have h2 : IntervalIntegrable (fun t => g t*A t) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
      (hg.mul ((continuousOn_id.log ne).add continuousOn_const)).integrableOn_Icc
  have he : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n/n) = ∫ t in (1 : ℝ)..x, g t*S t := by
    rw [← sum_harmonic_zero, h, show f x = 0 by simp [f,hp.ne'], zero_mul, zero_sub,
      intervalIntegral.integral_of_le hx, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change -(deriv f t * S t) = g t * S t
    rw [(hd t (Ioc_subset_Icc_self ht)).deriv, neg_mul, neg_neg]
  rw [he, ← log_kernel_main hx k, ← intervalIntegral.integral_sub h1 h2]
  have hl := log_nonneg hx
  apply integral_error_le hx (by positivity) (h1.sub h2)
  intro t ht
  have ht' := hn t ht
  have hs : |S t - A t| ≤ 2/t := by
    have eq := sum_harmonic_zero ⌊t⌋₊ (fun _ => 1)
    simp only [one_mul,one_div] at eq
    unfold S c
    rw [eq]
    exact abs_harmonic_floor_sub_log_gamma ht.1
  have hlt := log_nonneg ((one_le_div ht').2 ht.2)
  have hgl : g t ≤ ((k : ℝ)+1)*log x^k/t :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlt (log_le_log (div_pos hp ht') (div_le_self hp.le ht.1)) k)
        (by positivity)) ht'.le
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ g t by unfold g; positivity)]
  exact (mul_le_mul hgl hs (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Legendre.Density.Moment
