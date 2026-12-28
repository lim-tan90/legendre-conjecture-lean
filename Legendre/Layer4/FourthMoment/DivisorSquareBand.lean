/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DivisorSquareAsymptotic

@[expose] public section
namespace Legendre.Density.Moment
open Real Filter Topology

theorem divisorSquareCubicCoeff_pos : 0 < divisorSquareCubicCoeff := by
  have hg : 0 < eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have hs : 0 ≤ squareLogMoment := by
    apply tsum_nonneg
    intro d
    cases d with
    | zero => simp
    | succ d => exact div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_pos d)) (sq_nonneg _)
  unfold divisorSquareCubicCoeff
  positivity

private theorem band_poly {L u D : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ u) (hd : u ≤ D) :
    |((L+u)^4/(4*π^2) + divisorSquareCubicCoeff*(L+u)^3) -
      (L^4/(4*π^2)+divisorSquareCubicCoeff*L^3) - u/π^2*L^3| ≤
      ((6*D^2+4*D^3+D^4)/(4*π^2) +
        divisorSquareCubicCoeff*(3*D+3*D^2+D^3))*(1+L)^2 := by
  have hb := divisorSquareCubicCoeff_pos
  have hD := hu.trans hd
  have h1 : 1 ≤ (1+L)^2 := one_le_pow₀ (by linarith)
  have h2 : L ≤ (1+L)^2 := by nlinarith
  have h3 : L^2 ≤ (1+L)^2 := by nlinarith
  rw [show ((L+u)^4/(4*π^2) + divisorSquareCubicCoeff*(L+u)^3) -
      (L^4/(4*π^2)+divisorSquareCubicCoeff*L^3) - u/π^2*L^3 =
      (6*u^2*L^2+4*u^3*L+u^4*1)/(4*π^2) +
        divisorSquareCubicCoeff*(3*u*L^2+3*u^2*L+u^3*1) by ring,
      abs_of_nonneg (by positivity)]
  calc
    _ ≤ (6*D^2*(1+L)^2+4*D^3*(1+L)^2+D^4*(1+L)^2)/(4*π^2) +
        divisorSquareCubicCoeff*(3*D*(1+L)^2+3*D^2*(1+L)^2+D^3*(1+L)^2) := by gcongr
    _ = _ := by ring

/-- Real endpoints and a variable ratio in a fixed compact range.
Subtraction cancels the common cubic term. -/
theorem harmonicDivisorSquare_band {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x c : ℝ, 1 ≤ x → 1 ≤ c → c ≤ R →
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊c*x⌋₊, (n.divisors.card : ℝ)^2/n) -
        log c/π^2*log x^3| ≤ C*(1+log x)^2 := by
  obtain ⟨A,hA,ha⟩ := abs_harmonicDivisorSquare_sub_two_terms
  let D := log R
  let B := (6*D^2+4*D^3+D^4)/(4*π^2) + divisorSquareCubicCoeff*(3*D+3*D^2+D^3)
  have hd : 0 ≤ D := log_nonneg hR
  have hb := divisorSquareCubicCoeff_pos
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A*(1+D)^2+A+B,by positivity,fun x c hx hc hcr => ?_⟩
  have hx' := zero_lt_one.trans_le hx
  have hc' := zero_lt_one.trans_le hc
  have hcx := le_mul_of_one_le_left hx'.le hc
  have hi : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊c*x⌋₊, (n.divisors.card : ℝ)^2/n) =
      harmonicDivisorSquare (c*x) - harmonicDivisorSquare x := by
    unfold harmonicDivisorSquare
    rw [show Finset.Icc 1 ⌊c*x⌋₊ = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊c*x⌋₊ by
      have hh := Nat.floor_mono hcx
      ext n
      simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
      omega, Finset.sum_union (by
        simp only [Finset.disjoint_left,Finset.mem_Icc,Finset.mem_Ioc]
        omega)]
    ring
  rw [hi]
  have hl := log_nonneg hx
  have hu := log_nonneg hc
  have huD : log c ≤ D := log_le_log hc' hcr
  have ht := ha (c*x) (hx.trans hcx)
  rw [log_mul hc'.ne' hx'.ne', add_comm (log c)] at ht
  have hr : 1+(log x+log c) ≤ (1+D)*(1+log x) := by nlinarith
  have h := ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hA.le)
  have he := (abs_sub _ _).trans (add_le_add h (ha x hx))
  have hh := (abs_add_le _ _).trans (add_le_add he (band_poly hl hu huD))
  convert hh using 1
  · congr 1
    ring
  · unfold B
    ring

/-- For a varying upper endpoint the normalized band energy tracks the
logarithm of its ratio to the lower endpoint. -/
theorem harmonicDivisorSquare_band_tendsto {c : ℝ → ℝ} {a : ℝ}
    (hc : Tendsto c atTop (𝓝 a)) (h : ∀ᶠ x in atTop, 1 ≤ c x) :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊c x*x⌋₊,
      (n.divisors.card : ℝ)^2/n)/log x^3) atTop (𝓝 (log a/π^2)) := by
  have ha : 1 ≤ a := ge_of_tendsto hc h
  obtain ⟨C,hC,hb⟩ := harmonicDivisorSquare_band (R := a+1) (by linarith)
  have hl : Tendsto (fun x : ℝ => log (c x)/π^2) atTop (𝓝 (log a/π^2)) :=
    (hc.log (zero_lt_one.trans_le ha).ne').div_const _
  let F := fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊c x*x⌋₊, (n.divisors.card : ℝ)^2/n)/log x^3
  have he : Tendsto (fun x => F x - log (c x)/π^2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ => (4*C)*(log x)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using
        (tendsto_const_nhds (x := 4*C)).mul (tendsto_inv_atTop_zero.comp tendsto_log_atTop)
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ), h, hc.eventually (ge_mem_nhds
      (show a < a+1 by linarith)),(tendsto_atTop.1 tendsto_log_atTop) 1] with x hx h1 h2 hx'
    have hp := zero_lt_one.trans_le hx'
    unfold F
    rw [Real.norm_eq_abs,div_sub' (pow_ne_zero 3 hp.ne'),mul_comm (log x^3),abs_div,abs_of_pos (pow_pos hp _)]
    apply (div_le_div_of_nonneg_right (hb x _ hx h1 h2) (pow_pos hp _).le).trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith : 0 ≤ 1+log x) (by linarith : 1+log x ≤ 2*log x) 2) hC.le)
        (pow_pos hp _).le).trans_eq
    field_simp
    ring
  simpa only [sub_add_cancel,zero_add] using he.add hl

end Legendre.Density.Moment
