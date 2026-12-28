/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer4.FourthMoment.DivisorSquareScale

@[expose] public section
namespace Legendre.Density.Moment
open Real

private theorem truncated_four {L u : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ u) :
    |(max (L-2*u) 0)^4 - (L^4-8*u*L^3)| ≤ 24*u^2*L^2 := by
  rcases le_total (2*u) L with h|h
  · rw [max_eq_left (by linarith)]
    have h1 : 0 ≤ u^2*(L-2*u)^2 := by positivity
    have h2 : 0 ≤ u^2*(2*L-u)*u := by
      have : 0 ≤ 2*L-u := by linarith
      positivity
    apply abs_le.mpr
    constructor
    · nlinarith only [h1,show 0 ≤ u^2*L^2 by positivity,sq_nonneg (u^2)]
    · nlinarith only [h2]
  · rw [max_eq_right (by linarith),zero_pow (by decide : 4 ≠ 0)]
    have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ u*L^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ L^3 by positivity)
    exact abs_le.mpr ⟨by nlinarith [show 0 ≤ u*L^3 by positivity],
      by nlinarith [show 0 ≤ u^2*L^2 by positivity]⟩

private theorem truncated_three {L u : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ u) :
    |(max (L-2*u) 0)^3 - L^3| ≤ 6*u*L^2 := by
  let v := max (L-2*u) 0
  have hv : 0 ≤ v := le_max_right _ _
  have hm : v ≤ L := max_le (by linarith) hl
  have hd : L-v ≤ 2*u := by linarith [show L-2*u ≤ v from le_max_left _ _]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hm 3))]
  calc
    L^3-v^3 = (L-v)*(L^2+L*v+v^2) := by ring
    _ ≤ 2*u*(3*L^2) := mul_le_mul hd
      (by nlinarith [mul_le_mul_of_nonneg_left hm hl,pow_le_pow_left₀ hv hm 2])
      (by positivity) (by positivity)
    _ = _ := by ring

/-- The first logarithmic moment of the reciprocal square weights. -/
noncomputable def squareLogMoment : ℝ := ∑' d : ℕ, log d/(d : ℝ)^2

private theorem hasSum_truncated (a b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    HasSum (fun d : ℕ => (a*(max (log x-2*log d) 0)^4+b*(max (log x-2*log d) 0)^3)/(d : ℝ)^2)
      (∑ d ∈ Finset.Icc 1 ⌊√x⌋₊, (a*log (x/(d : ℝ)^2)^4+b*log (x/(d : ℝ)^2)^3)/(d : ℝ)^2) := by
  let f := fun d : ℕ => (a*(max (log x-2*log d) 0)^4+b*(max (log x-2*log d) 0)^3)/(d : ℝ)^2
  let S := Finset.Icc 1 ⌊√x⌋₊
  have hp := zero_lt_one.trans_le hx
  have he (d : ℕ) (hd : d ∉ S) : f d = 0 := by
    by_cases hz : d = 0
    · simp [f,hz]
    have h : ⌊√x⌋₊ < d := by
      simp only [S,Finset.mem_Icc] at hd
      omega
    have h1 := (Nat.floor_lt (sqrt_nonneg x)).1 h
    have h2 := log_le_log hp ((sq_sqrt hp.le).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg x) h1.le 2))
    rw [log_pow,Nat.cast_ofNat] at h2
    simp [f,max_eq_right (sub_nonpos.mpr h2)]
  have hf : HasSum f (∑ d ∈ S, f d) := hasSum_sum_of_ne_finset_zero he
  convert hf using 1
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast h1
  have h := (pow_le_pow_left₀ hd'.le ((Nat.le_floor_iff (sqrt_nonneg x)).1 h2) 2).trans_eq
    (sq_sqrt hp.le)
  have hlog := log_le_log (by positivity) h
  rw [log_pow,Nat.cast_ofNat] at hlog
  simp only [f,log_div hp.ne' (pow_ne_zero 2 hd'.ne'),log_pow,Nat.cast_ofNat,
    max_eq_left (sub_nonneg.mpr hlog)]

private theorem abs_hasSum_le {u v : ℕ → ℝ} {a b : ℝ}
    (hu : HasSum u a) (hv : HasSum v b) (h : ∀ d, |u d| ≤ v d) : |a| ≤ b := by
  rw [← hu.tsum_eq,← hv.tsum_eq,← Real.norm_eq_abs]
  have hs := hu.summable.norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hv.summable)

/-- Retaining the first derivative of the quartic under the square scaling
accounts for the entire cubic shift. -/
theorem abs_square_scaled_two_terms (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ Finset.Icc 1 ⌊√x⌋₊, (a*log (x/(d : ℝ)^2)^4+b*log (x/(d : ℝ)^2)^3)/(d : ℝ)^2) -
        ((a*log x^4+b*log x^3)*(π^2/6)-8*a*log x^3*squareLogMoment)| ≤ C*log x^2 := by
  let Q := ∑' d : ℕ, log d^2/(d : ℝ)^2
  have hs : HasSum (fun d : ℕ => log d/(d : ℝ)^2) squareLogMoment := by
    simpa [squareLogMoment] using (summable_log_pow_div_sq 0).hasSum
  have ht : HasSum (fun d : ℕ => log d^2/(d : ℝ)^2) Q := (summable_log_pow_div_sq 1).hasSum
  have hn : 0 ≤ squareLogMoment := by
    apply tsum_nonneg
    intro d
    cases d with
    | zero => simp
    | succ d => exact div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_pos d)) (sq_nonneg _)
  have hq : 0 ≤ Q := tsum_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨|a| *24*Q+|b| *6*squareLogMoment,by positivity,fun x hx => ?_⟩
  let L := log x
  have hl : 0 ≤ L := log_nonneg hx
  have hm := (hasSum_zeta_two.mul_left (a*L^4+b*L^3)).sub (hs.mul_left (8*a*L^3))
  have he := (hasSum_truncated a b hx).sub hm
  apply abs_hasSum_le he (((ht.mul_left (|a| *24)).add (hs.mul_left (|b| *6))).mul_right (L^2))
  intro d
  have hu : 0 ≤ log d := by
    cases d with
    | zero => simp
    | succ d => exact log_nonneg (by exact_mod_cast Nat.succ_pos d)
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (truncated_four hl hu) (abs_nonneg a))
    (mul_le_mul_of_nonneg_left (truncated_three hl hu) (abs_nonneg b))
  rw [← abs_mul,← abs_mul] at h
  have hh := div_le_div_of_nonneg_right ((abs_add_le _ _).trans h) (sq_nonneg (d : ℝ))
  rw [← abs_of_nonneg (sq_nonneg (d : ℝ)),← abs_div,abs_of_nonneg (sq_nonneg (d : ℝ))] at hh
  convert hh using 1
  · congr 1
    simp only [L,div_eq_mul_inv]
    ring
  · ring

end Legendre.Density.Moment
