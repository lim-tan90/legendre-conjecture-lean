/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.DirichletMeanValueSharp
public import Legendre.Layer4.Exponential.InverseSqrtDifferencing
public import Legendre.Layer4.Exponential.WeightedLogWeyl

@[expose] public section
namespace Legendre.Density
open Complex MeasureTheory
open Oscillation Oscillation.Tools

private theorem ordered_log_kernel_comparison {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    |(Real.log x-Real.log y)⁻¹-√(x*y)*(x-y)⁻¹| ≤ 1 := by
  have hx : 0 < x := hy.trans hyx
  have hd : 0 < x-y := sub_pos.mpr hyx
  let L := Real.log x-Real.log y
  have hL : 0 < L := sub_pos.mpr (Real.strictMonoOn_log hy hx hyx)
  have hLlo : (x-y)/x ≤ L := log_gap_lower hy hx
  have hLhi : L ≤ (x-y)/y := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    convert h using 1
    field_simp
  have hqlo : y ≤ (x-y)/L := (le_div_iff₀ hL).2 (by
    have h := (le_div_iff₀ hy).1 hLhi
    simpa only [mul_comm] using h)
  have hqhi : (x-y)/L ≤ x := (div_le_iff₀ hL).2 (by
    have h := (div_le_iff₀ hx).1 hLlo
    simpa only [mul_comm] using h)
  have hslo : y ≤ √(x*y) := by
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hyx.le hy.le)
    simpa only [← pow_two y, Real.sqrt_sq hy.le] using h
  have hshi : √(x*y) ≤ x := by
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hyx.le hx.le)
    simpa only [← pow_two x, Real.sqrt_sq hx.le] using h
  have he : L⁻¹-√(x*y)*(x-y)⁻¹ = ((x-y)/L-√(x*y))/(x-y) := by
    field_simp
  change |L⁻¹-√(x*y)*(x-y)⁻¹| ≤ _
  rw [he, abs_div, abs_of_pos hd, div_le_one hd]
  apply abs_le.mpr
  exact ⟨by linarith only [hqlo,hshi],by linarith only [hqhi,hslo]⟩

/-- A logarithmic reciprocal kernel differs from the scaled linear kernel
by a bounded term, including the zero diagonal. -/
theorem abs_log_reciprocal_sub_scaled_linear_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |(Real.log x-Real.log y)⁻¹-√(x*y)*(x-y)⁻¹| ≤ 1 := by
  rcases lt_trichotomy y x with h|h|h
  · exact ordered_log_kernel_comparison hy h
  · subst y
    simp
  · have hb := ordered_log_kernel_comparison hx h
    rwa [show Real.log y-Real.log x = -(Real.log x-Real.log y) by ring,
      show y-x = -(x-y) by ring,inv_neg,inv_neg,mul_comm y x,mul_neg,neg_sub_neg,abs_sub_comm] at hb

/-- Reciprocal square roots up to the cutoff total at most twice its square root. -/
theorem sum_inv_sqrt_Icc_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (√(n : ℝ))⁻¹) ≤ 2*√(N : ℝ) := by
  have h := sum_range_offset_eq_Ioc 0 N (fun n => (√(n : ℝ))⁻¹)
  rw [show Finset.Ioc (0 : ℕ) (0+N) = Finset.Icc 1 N by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_Icc,zero_add]
    omega] at h
  rw [← h]
  simpa only [zero_add,Nat.cast_add,Nat.cast_one,add_comm] using sum_inverse_sqrt_le N

/-- Transfer the logarithmic endpoint Hilbert sum to the integer lattice.
The integer Hilbert bound charges each coefficient its own index. -/
theorem norm_logarithmic_hilbertPhaseSum_le (N : ℕ) (a : Finset.Icc 1 N → ℂ) (t : ℝ) :
    let S := Finset.Icc 1 N
    let ν : S → ℝ := fun n => -Real.log (n.val : ℝ)
    ‖hilbertPhaseSum ν a t‖ ≤
      Real.pi*(∑ n : S, (n.val : ℝ)*‖a n‖^2)+(∑ n : S, ‖a n‖)^2 := by
  dsimp only
  let S := Finset.Icc 1 N
  let ν : S → ℝ := fun n => -Real.log (n.val : ℝ)
  let ξ : S → ℝ := fun n => -(n.val : ℝ)
  let u : S → ℂ := fun n => star (a n*realPhase (ν n) t*(√(n.val : ℝ) : ℝ))
  let R : S → S → ℝ := fun m n => LargeSieve.reciprocalKernel (ν m) (ν n)-
    √((n.val : ℝ)*(m.val : ℝ))*LargeSieve.reciprocalKernel (ξ m) (ξ n)
  have hn (n : S) : 0 < (n.val : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp n.property).1
  have hR (m n : S) : |R m n| ≤ 1 := by
    dsimp only [R,ν,ξ,LargeSieve.reciprocalKernel]
    simp only [neg_sub_neg]
    exact abs_log_reciprocal_sub_scaled_linear_le (hn n) (hn m)
  have hξ : LargeSieve.LineSeparated ξ 1 := by
    intro m n hne
    have hmne : m.val ≠ n.val := fun he => hne (Subtype.ext he)
    dsimp only [ξ]
    rw [neg_sub_neg]
    rcases lt_or_gt_of_ne hmne with h|h
    · have hmn : (m.val : ℝ)+1 ≤ n.val := by exact_mod_cast (show m.val+1 ≤ n.val by omega)
      rw [abs_of_nonneg (by linarith only [hmn])]
      linarith only [hmn]
    · have hnm : (n.val : ℝ)+1 ≤ m.val := by exact_mod_cast (show n.val+1 ≤ m.val by omega)
      rw [abs_of_nonpos (by linarith only [hnm])]
      linarith only [hnm]
  let H := ∑ m : S, ∑ n : S, star (u m)*(LargeSieve.reciprocalKernel (ξ m) (ξ n) : ℂ)*u n
  let E := ∑ m : S, ∑ n : S, a m*star (a n)*realPhase (ν m-ν n) t*(R m n : ℂ)
  have hsplit : hilbertPhaseSum ν a t = H+E := by
    dsimp only [hilbertPhaseSum,H,E]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    have he : (LargeSieve.reciprocalKernel (ν m) (ν n) : ℂ) =
        (√((n.val : ℝ)*(m.val : ℝ)) : ℝ) *
          (LargeSieve.reciprocalKernel (ξ m) (ξ n) : ℂ)+(R m n : ℂ) := by
      dsimp only [R]
      push_cast
      ring
    rw [he,mul_add]
    congr 1
    dsimp only [u]
    rw [star_star,← realPhase_mul_conj,Real.sqrt_mul (hn n).le,Complex.ofReal_mul]
    simp only [star_mul,star_def,Complex.conj_ofReal]
    ring
  have hH : ‖H‖ ≤ Real.pi*(∑ n : S, (n.val : ℝ)*‖a n‖^2) := by
    have h := LargeSieve.reciprocal_hilbert_bound ξ (by norm_num : (0 : ℝ) < 1) hξ u
    have he (n : S) : ‖u n‖^2 = (n.val : ℝ)*‖a n‖^2 := by
      dsimp only [u]
      rw [norm_star,norm_mul,norm_mul,norm_realPhase,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hn n).le,mul_comm]
    simpa only [H,div_one,he] using h
  have hE : ‖E‖ ≤ (∑ n : S, ‖a n‖)^2 := by
    apply (norm_sum_le _ _).trans
    have h' (m n : S) :
        ‖a m*star (a n)*realPhase (ν m-ν n) t*(R m n : ℂ)‖ ≤ ‖a m‖*‖a n‖ := by
      simp only [norm_mul,norm_star,norm_realPhase,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) (hR m n)
    have hsum : (∑ m : S, ‖∑ n : S, a m*star (a n)*realPhase (ν m-ν n) t*(R m n : ℂ)‖) ≤
        ∑ m : S, ∑ n : S, ‖a m‖*‖a n‖ :=
      Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => h' m n)
    apply hsum.trans_eq
    simp_rw [← Finset.mul_sum,← Finset.sum_mul,← pow_two]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hH hE)

/-- A mean-square error for arbitrary coefficients with the index-weighted
energy and a squared absolute coefficient sum. -/
theorem abs_integral_dirichletPolynomial_sub_diagonal_le_index_energy
    (N : ℕ) (a : ℕ → ℂ) (A B : ℝ) :
    |(∫ t : ℝ in A..B, ‖dirichletPolynomial N a t‖^2)-
      (B-A)*coefficientEnergy (Finset.Icc 1 N) a| ≤
      2*(Real.pi*(∑ n ∈ Finset.Icc 1 N, (n : ℝ)*‖a n‖^2)+
        (∑ n ∈ Finset.Icc 1 N, ‖a n‖)^2) := by
  by_cases hN : N = 0
  · subst N
    simp [dirichletPolynomial,exponentialSum,coefficientEnergy]
  let S := Finset.Icc 1 N
  let ν : S → ℝ := fun n => -Real.log (n.val : ℝ)
  let b : S → ℂ := fun n => a n.val
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hpoly (t : ℝ) : exponentialSum Finset.univ b ν t = dirichletPolynomial N a t := by
    unfold exponentialSum dirichletPolynomial
    exact Finset.sum_coe_sort S (fun n => a n*realPhase (-Real.log (n : ℝ)) t)
  have henergy : coefficientEnergy Finset.univ b = coefficientEnergy S a :=
    Finset.sum_coe_sort S (fun n => ‖a n‖^2)
  have hdecomp := integral_exponentialSum_hilbert_decomposition ν b (one_div_pos.mpr hNpos)
    (dirichlet_frequencies_separated N) A B
  simp_rw [hpoly,henergy] at hdecomp
  have hc : Complex.ofReal ((∫ t : ℝ in A..B, ‖dirichletPolynomial N a t‖^2)-
      (B-A)*coefficientEnergy S a) = I⁻¹*(hilbertPhaseSum ν b B-hilbertPhaseSum ν b A) := by
    rw [Complex.ofReal_sub,hdecomp]
    ring
  have hH (t : ℝ) : ‖hilbertPhaseSum ν b t‖ ≤
       Real.pi*(∑ n ∈ S, (n : ℝ)*‖a n‖^2)+(∑ n ∈ S, ‖a n‖)^2 := by
    have h := norm_logarithmic_hilbertPhaseSum_le N b t
    dsimp only [b] at h
    rwa [Finset.sum_coe_sort S (fun n => (n : ℝ)*‖a n‖^2),
      Finset.sum_coe_sort S (fun n => ‖a n‖)] at h
  have h := norm_sub_le (hilbertPhaseSum ν b B) (hilbertPhaseSum ν b A)
  have hb := h.trans (add_le_add (hH B) (hH A))
  have hh : ‖I⁻¹*(hilbertPhaseSum ν b B-hilbertPhaseSum ν b A)‖ ≤
      2*(Real.pi*(∑ n ∈ S, (n : ℝ)*‖a n‖^2)+(∑ n ∈ S, ‖a n‖)^2) := by
    rw [norm_mul,norm_inv,norm_I,inv_one,one_mul]
    exact hb.trans_eq (by ring)
  rwa [← hc,Complex.norm_real,Real.norm_eq_abs] at hh

private theorem norm_critical_hilbertPhaseSum_le (N : ℕ) (t : ℝ) :
    let S := Finset.Icc 1 N
    let ν : S → ℝ := fun n => -Real.log (n.val : ℝ)
    let a : S → ℂ := fun n => (((√(n.val : ℝ))⁻¹ : ℝ) : ℂ)
    ‖hilbertPhaseSum ν a t‖ ≤ (Real.pi+4)*(N : ℝ) := by
  dsimp only
  let S := Finset.Icc 1 N
  let a : S → ℂ := fun n => (((√(n.val : ℝ))⁻¹ : ℝ) : ℂ)
  have hn (n : S) : 0 < (n.val : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp n.property).1
  have ha (n : S) : ‖a n‖ = (√(n.val : ℝ))⁻¹ := by
    rw [show a n = (((√(n.val : ℝ))⁻¹ : ℝ) : ℂ) from rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hw (n : S) : (n.val : ℝ)*‖a n‖^2 = 1 := by
    rw [ha,inv_pow,Real.sq_sqrt (hn n).le,mul_inv_cancel₀ (hn n).ne']
  have h := norm_logarithmic_hilbertPhaseSum_le N a t
  simp_rw [hw,ha] at h
  have hs : (∑ n : S, (√(n.val : ℝ))⁻¹) ≤ 2*√(N : ℝ) :=
    (Finset.sum_coe_sort S (fun n : ℕ => (√(n : ℝ))⁻¹)).trans_le (sum_inv_sqrt_Icc_le N)
  have ht : (∑ n : S, (√(n.val : ℝ))⁻¹)^2 ≤ 4*(N : ℝ) := by
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hs 2
    rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg N),show (2 : ℝ)^2 = 4 by norm_num] at hpow
  have hc : (∑ _ : S, (1 : ℝ)) = (N : ℝ) := by simp [S,Nat.card_Icc]
  rw [hc] at h
  calc
    _ ≤ Real.pi*(N : ℝ)+(∑ n : S, (√(n.val : ℝ))⁻¹)^2 := h
    _ ≤ Real.pi*(N : ℝ)+4*(N : ℝ) := add_le_add_right ht _
    _ = _ := by ring

/-- The critical-line Dirichlet sum has harmonic diagonal and an O(N)
interval error with an absolute coefficient, independently of the endpoints. -/
theorem abs_integral_critical_euler_sum_sub_harmonic (N : ℕ) (A B : ℝ) :
    |(∫ t : ℝ in A..B, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-((1/2 : ℂ)+(t : ℂ)*I))‖^2)-
        (B-A)*(harmonic N : ℝ)| ≤ 2*(Real.pi+4)*(N : ℝ) := by
  by_cases hN : N = 0
  · subst N
    simp
  let S := Finset.Icc 1 N
  let ν : S → ℝ := fun n => -Real.log (n.val : ℝ)
  let a : S → ℂ := fun n => (((√(n.val : ℝ))⁻¹ : ℝ) : ℂ)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hn (n : S) : 0 < (n.val : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp n.property).1
  have hpoly (t : ℝ) : exponentialSum Finset.univ a ν t =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-((1/2 : ℂ)+(t : ℂ)*I)) := by
    unfold exponentialSum
    dsimp [ν,a]
    rw [← Finset.sum_coe_sort S (fun n : ℕ => (n : ℂ)^(-((1/2 : ℂ)+(t : ℂ)*I)))]
    apply Finset.sum_congr rfl
    intro n _
    rw [realPhase_neg_log_eq_cpow (hn n),Complex.ofReal_natCast]
    have h := real_weight_cpow n.val (by exact_mod_cast hn n) (1/2) t
    rw [Complex.real_smul,Real.rpow_neg (hn n).le,← Real.sqrt_eq_rpow] at h
    have hc : (((1/2 : ℝ) : ℂ)) = (1/2 : ℂ) := by norm_num
    rwa [hc] at h
  have henergy : coefficientEnergy Finset.univ a = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    unfold coefficientEnergy
    rw [← Finset.sum_coe_sort S (fun n : ℕ => (((n : ℚ)⁻¹ : ℚ) : ℝ))]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [a]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_pow,
      Real.sq_sqrt (hn n).le,Rat.cast_inv,Rat.cast_natCast]
  have hdecomp := integral_exponentialSum_hilbert_decomposition ν a (one_div_pos.mpr hNp)
    (dirichlet_frequencies_separated N) A B
  simp_rw [hpoly,henergy] at hdecomp
  have hc : Complex.ofReal ((∫ t : ℝ in A..B,
        ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-((1/2 : ℂ)+(t : ℂ)*I))‖^2)-
        (B-A)*(harmonic N : ℝ)) = I⁻¹*(hilbertPhaseSum ν a B-hilbertPhaseSum ν a A) := by
    rw [Complex.ofReal_sub,hdecomp]
    ring
  have h := norm_sub_le (hilbertPhaseSum ν a B) (hilbertPhaseSum ν a A)
  have hh : ‖I⁻¹*(hilbertPhaseSum ν a B-hilbertPhaseSum ν a A)‖ ≤ 2*(Real.pi+4)*(N : ℝ) := by
    rw [norm_mul,norm_inv,norm_I,inv_one,one_mul]
    exact (h.trans (add_le_add (norm_critical_hilbertPhaseSum_le N B)
      (norm_critical_hilbertPhaseSum_le N A))).trans_eq (by ring)
  rwa [← hc,Complex.norm_real,Real.norm_eq_abs] at hh

end Legendre.Density
