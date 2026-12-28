/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DivisorSquareAsymptotic

@[expose] public section
namespace Legendre.Density.Moment
open Real MeasureTheory Set

private noncomputable def powerDensity (q t : ℝ) := q*t^(q-1)

private theorem powerDensity_cont {x : ℝ} (hx : 1 ≤ x) (q : ℝ) :
    ContinuousOn (powerDensity q) (uIcc 1 x) := by
  rw [uIcc_of_le hx]
  apply continuousOn_const.mul
  intro t ht
  exact (Real.hasDerivAt_rpow_const (p := q-1)
    (.inl (zero_lt_one.trans_le ht.1).ne')).continuousAt.continuousWithinAt

private theorem divisor_abel {x : ℝ} (hx : 1 ≤ x) (q : ℝ) :
    IntervalIntegrable (fun t => powerDensity q t * harmonicDivisorSquare t) volume 1 x ∧
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2*(n : ℝ)^(q-1)) =
      x^q*harmonicDivisorSquare x -
        ∫ t in (1 : ℝ)..x, powerDensity q t*harmonicDivisorSquare t := by
  let f := fun t : ℝ => t^q
  let c := fun n : ℕ => (n.divisors.card : ℝ)^2/n
  have hz : c 0 = 0 := by simp [c]
  have hs (t : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) = harmonicDivisorSquare t := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons,hz,zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc]
    rfl
  have hd (t : ℝ) (ht : t ∈ Icc 1 x) : HasDerivAt f (powerDensity q t) t :=
    Real.hasDerivAt_rpow_const (.inl (zero_lt_one.trans_le ht.1).ne')
  have hc := powerDensity_cont hx q
  rw [uIcc_of_le hx] at hc
  have hi : IntegrableOn (deriv f) (Icc 1 x) :=
    hc.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    simpa only [hs] using integrableOn_mul_sum_Icc (m := 0) c zero_le_one hc.integrableOn_Icc
  have h := sum_mul_eq_sub_integral_mul₀ c hz x (fun t ht => (hd t ht).differentiableAt) hi
  simp only [hs] at h
  rw [intervalIntegral.integral_of_le hx]
  convert h using 1
  · rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons,hz,mul_zero,zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc]
    apply Finset.sum_congr rfl
    intro n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    unfold f c
    rw [Real.rpow_sub_one hp.ne']
    ring
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t (Ioc_subset_Icc_self ht)).deriv]

private noncomputable def diagonalMain (t : ℝ) :=
  log t^4/(4*π^2) + divisorSquareCubicCoeff*log t^3

private noncomputable def correction (q : ℝ) :=
  (3*divisorSquareCubicCoeff - 3/(q*π^2))/q

private noncomputable def diagonalDerivative (q t : ℝ) :=
  diagonalMain t + correction q*log t^2

private theorem diagonal_primitive {x q : ℝ} (hx : 1 ≤ x) (hq : 0 < q) :
    IntervalIntegrable (fun t => powerDensity q t*diagonalDerivative q t) volume 1 x ∧
    (∫ t in (1 : ℝ)..x, powerDensity q t*diagonalDerivative q t) =
      x^q*diagonalMain x - x^q*log x^3/(q*π^2) := by
  let F := fun t : ℝ => t^q*diagonalMain t - t^q*log t^3/(q*π^2)
  have hn (t : ℝ) (ht : t ∈ uIcc 1 x) : 0 < t :=
    zero_lt_one.trans_le ((uIcc_of_le hx ▸ ht : t ∈ Icc 1 x).1)
  have hd (t : ℝ) (ht : t ∈ uIcc 1 x) :
      HasDerivAt F (powerDensity q t*diagonalDerivative q t) t := by
    have hp := hn t ht
    have h := hasDerivAt_log hp.ne'
    have h₁ := (h.pow 4).div_const (4*π^2) |>.add ((h.pow 3).const_mul divisorSquareCubicCoeff)
    have hq' := Real.hasDerivAt_rpow_const (p := q) (.inl hp.ne')
    have hf := (hq'.mul h₁).sub ((hq'.mul (h.pow 3)).div_const (q*π^2))
    convert hf using 1
    · rfl
    unfold powerDensity diagonalDerivative diagonalMain correction
    norm_num
    rw [Real.rpow_sub_one hp.ne']
    field_simp
    ring
  have hc : ContinuousOn (diagonalDerivative q) (uIcc 1 x) := by
    have hl : ContinuousOn log (uIcc 1 x) := continuousOn_id.log fun t ht => (hn t ht).ne'
    exact (((hl.pow 4).div_const _).add (continuousOn_const.mul (hl.pow 3))).add
      (continuousOn_const.mul (hl.pow 2))
  have hi : IntervalIntegrable (fun t => powerDensity q t*diagonalDerivative q t) volume 1 x :=
    ((powerDensity_cont hx q).mul hc).intervalIntegrable
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F,diagonalMain]

private theorem density_integral {x q : ℝ} (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, powerDensity q t) = x^q-1 := by
  have hd (t : ℝ) (ht : t ∈ uIcc 1 x) :
      HasDerivAt (fun u : ℝ => u^q) (powerDensity q t) t :=
    Real.hasDerivAt_rpow_const (.inl
      (zero_lt_one.trans_le (uIcc_of_le hx ▸ ht : t ∈ Icc 1 x).1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (powerDensity_cont hx q).intervalIntegrable,
    Real.one_rpow]

private theorem density_bound {x q : ℝ} (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, |powerDensity q t|) ≤ max (x^q) 1 := by
  have hp := zero_lt_one.trans_le hx
  rcases le_total 0 q with hq|hq
  · have he : (∫ t in (1 : ℝ)..x, |powerDensity q t|) = ∫ t in (1 : ℝ)..x, powerDensity q t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hn := zero_le_one.trans (uIcc_of_le hx ▸ ht : t ∈ Icc 1 x).1
      exact abs_of_nonneg (mul_nonneg hq (rpow_nonneg hn _))
    rw [he,density_integral hx]
    exact (sub_le_self _ zero_le_one).trans (le_max_left _ _)
  · have he : (∫ t in (1 : ℝ)..x, |powerDensity q t|) = ∫ t in (1 : ℝ)..x, -powerDensity q t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hn := zero_le_one.trans (uIcc_of_le hx ▸ ht : t ∈ Icc 1 x).1
      exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hq (rpow_nonneg hn _))
    rw [he,intervalIntegral.integral_neg,density_integral hx,neg_sub]
    exact (sub_le_self _ (rpow_nonneg hp.le _)).trans (le_max_right _ _)

private theorem power_transfer {x q A B M : ℝ} (hx : 1 ≤ x)
    (h : ∀ t : ℝ, 1 ≤ t → |harmonicDivisorSquare t-diagonalMain t| ≤ A*(1+log t)^2)
    (hB : 0 ≤ B) (P : ℝ → ℝ)
    (hP : ∀ t : ℝ, 1 ≤ t → |harmonicDivisorSquare t-P t| ≤ B*(1+log t)^2)
    (hj : IntervalIntegrable (fun t => powerDensity q t*P t) volume 1 x)
    (hf : (∫ t in (1 : ℝ)..x, powerDensity q t*P t) = x^q*diagonalMain x-M) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2*(n : ℝ)^(q-1))-M| ≤
      (A+B)*max (x^q) 1*(1+log x)^2 := by
  have hp := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  obtain ⟨hi,he⟩ := divisor_abel hx q
  let K := B*(1+log x)^2
  have hk : 0 ≤ K := by unfold K; positivity
  have ht (t : ℝ) (h₁ : t ∈ Icc 1 x) :
      ‖harmonicDivisorSquare t - P t‖ ≤ K := by
    have hn := log_nonneg h₁.1
    have hm := log_le_log (zero_lt_one.trans_le h₁.1) h₁.2
    rw [Real.norm_eq_abs]
    exact (hP t h₁.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) hB)
  have hb : |(∫ t in (1 : ℝ)..x, powerDensity q t*harmonicDivisorSquare t) -
      (x^q*diagonalMain x-M)| ≤ max (x^q) 1*K := by
    rw [← hf,← intervalIntegral.integral_sub hi hj,← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm hx).trans
    have hw : ContinuousOn (fun t => |powerDensity q t| *K) (uIcc 1 x) :=
      (powerDensity_cont hx q).abs.mul (continuousOn_const (c := K))
    apply (intervalIntegral.integral_mono_on hx (hi.sub hj).norm hw.intervalIntegrable ?_).trans
    · rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (density_bound (q := q) hx) hk
    intro t ht'
    rw [← mul_sub,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht t ht') (abs_nonneg _)
  have hc : |x^q*(harmonicDivisorSquare x-diagonalMain x)| ≤ max (x^q) 1*(A*(1+log x)^2) := by
    rw [abs_mul,abs_of_pos (rpow_pos_of_pos hp _)]
    exact mul_le_mul (le_max_left _ _) (h x hx) (abs_nonneg _) (by positivity)
  rw [he]
  convert (abs_sub _ _).trans (add_le_add hc hb) using 1
  · congr 1
    ring
  · unfold K
    ring

/-- For every fixed positive q, the divisor-square moment with power q−1
has a cubic logarithmic main term and a quadratic logarithmic error. -/
theorem abs_divisorSquare_power_sum_sub_main {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2*(n : ℝ)^(q-1)) -
        x^q*log x^3/(q*π^2)| ≤ C*x^q*(1+log x)^2 := by
  obtain ⟨A,hA,h⟩ := abs_harmonicDivisorSquare_sub_two_terms
  let b := correction q
  refine ⟨A+(A+|b|),by positivity,fun x hx => ?_⟩
  obtain ⟨hj,hf⟩ := diagonal_primitive hx hq
  apply le_trans _ (le_of_eq (show (A+(A+|b|))*max (x^q) 1*(1+log x)^2 =
      (A+(A+|b|))*x^q*(1+log x)^2 by rw [max_eq_left (Real.one_le_rpow hx hq.le)]))
  apply power_transfer hx h (by positivity) (diagonalDerivative q) _ hj hf
  intro t ht
  have hn := log_nonneg ht
  rw [diagonalDerivative,← sub_sub,add_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (log t))]
  exact add_le_add (h t ht)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (by linarith) 2) (abs_nonneg _))

/-- The unweighted divisor-square summatory function at real cutoffs. -/
theorem abs_divisorSquare_sum_sub_main :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2) -
        x*log x^3/π^2| ≤ C*x*(1+log x)^2 := by
  simpa using abs_divisorSquare_power_sum_sub_main (q := 1) zero_lt_one

/-- The square-root weight used for critical polynomial estimates. -/
theorem abs_divisorSquare_inv_sqrt_sub_main :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2/√(n : ℝ)) -
        2*√x*log x^3/π^2| ≤ C*√x*(1+log x)^2 := by
  obtain ⟨C,hC,h⟩ := abs_divisorSquare_power_sum_sub_main (q := 1/2) (by norm_num)
  refine ⟨C,hC,fun x hx => ?_⟩
  have he (n : ℕ) : (n : ℝ)^((1:ℝ)/2-1) = (√(n : ℝ))⁻¹ := by
    rw [show (1:ℝ)/2-1 = -(1/2) by ring,rpow_neg (Nat.cast_nonneg _),sqrt_eq_rpow]
  have hh := h x hx
  simp only [he,← sqrt_eq_rpow] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  convert hh using 1
  congr 1
  ring

/-- The integral form stays uniform even at the harmonic exponent q = 0. -/
theorem abs_divisorSquare_power_sum_sub_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ q x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2*(n : ℝ)^(q-1)) -
        (∫ t in (1 : ℝ)..x, t^(q-1)*(log t^3/π^2+3*divisorSquareCubicCoeff*log t^2))| ≤
        C*max (x^q) 1*(1+log x)^2 := by
  obtain ⟨A,hA,h⟩ := abs_harmonicDivisorSquare_sub_two_terms
  refine ⟨A+A,by positivity,fun q x hx => ?_⟩
  let g := fun t : ℝ => t^(q-1)*(log t^3/π^2+3*divisorSquareCubicCoeff*log t^2)
  let F := fun t : ℝ => t^q*diagonalMain t
  have hn (t : ℝ) (ht : t ∈ uIcc 1 x) : 0 < t :=
    zero_lt_one.trans_le ((uIcc_of_le hx ▸ ht : t ∈ Icc 1 x).1)
  have hl : ContinuousOn log (uIcc 1 x) := continuousOn_id.log fun t ht => (hn t ht).ne'
  have hc : ContinuousOn diagonalMain (uIcc 1 x) :=
    ((hl.pow 4).div_const _).add (continuousOn_const.mul (hl.pow 3))
  have hg : ContinuousOn g (uIcc 1 x) := by
    refine ContinuousOn.mul ?_ (((hl.pow 3).div_const _).add (continuousOn_const.mul (hl.pow 2)))
    intro t ht
    exact (Real.hasDerivAt_rpow_const (p := q-1)
      (.inl (hn t ht).ne')).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => powerDensity q t*diagonalMain t) volume 1 x :=
    ((powerDensity_cont hx q).mul hc).intervalIntegrable
  apply power_transfer hx h hA.le diagonalMain h hi
  have hd (t : ℝ) (ht : t ∈ uIcc 1 x) :
      HasDerivAt F (powerDensity q t*diagonalMain t + g t) t := by
    have hp := hn t ht
    have ht' := hasDerivAt_log hp.ne'
    have h₁ := (ht'.pow 4).div_const (4*π^2) |>.add ((ht'.pow 3).const_mul divisorSquareCubicCoeff)
    convert (Real.hasDerivAt_rpow_const (p := q) (.inl hp.ne')).mul h₁ using 1
    · rfl
    unfold g powerDensity diagonalMain
    norm_num
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  rw [eq_sub_iff_add_eq,← intervalIntegral.integral_add hi hg.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.add hg.intervalIntegrable)]
  simp [F,diagonalMain]

end Legendre.Density.Moment
