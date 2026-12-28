/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The gcd-coordinate estimate adapts the local ZeroDetector/FrequencyLCM.lean
argument from openai/math (Apache-2.0), commit 4eaee87548250b2682affda7d05d947c05554bae,
lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyLCM.lean.
The first coordinate is restricted to divisors of the shift.
License: licenses/openai-math-Apache-2.0.txt.
-/
module
public import Legendre.Layer4.DivisorEnergy
public import Legendre.ZeroDetector.FrequencyLCM

@[expose] public section
namespace Legendre.Density.Moment
open Detector.Arithmetic.FrequencyLCM

private theorem small_divisors {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (n.divisors.card : ℝ) ≤ 2*(∑ d ∈ Finset.Icc 1 N.sqrt, if d ∣ n then (1 : ℝ) else 0) := by
  let S := (Finset.Icc 1 N.sqrt).filter (· ∣ n)
  have h : n.divisors ⊆ S ∪ S.image (fun d => n/d) := by
    intro d hd
    obtain ⟨hdn,hn'⟩ := Nat.mem_divisors.mp hd
    have hp := Nat.pos_of_dvd_of_pos hdn hn
    by_cases he : d ≤ N.sqrt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,he⟩,hdn⟩)
    have hdiv := Nat.div_mul_cancel hdn
    have hlt : n/d ≤ d := by
      by_contra! hgt
      exact he (Nat.le_sqrt.mpr ((Nat.mul_le_mul_right d hgt.le).trans (hdiv.le.trans hnN)))
    have hs : n/d ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨?_,Nat.le_sqrt.mpr ?_⟩,Nat.div_dvd_of_dvd hdn⟩
      · exact (Nat.one_le_div_iff hp).2 (Nat.le_of_dvd hn hdn)
      · exact (Nat.mul_le_mul_left _ hlt).trans (hdiv.le.trans hnN)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hs,Nat.div_div_self hdn hn'⟩)
  have hc := (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,two_mul]
  exact_mod_cast hc

private theorem shifted_count (N h a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((Finset.Icc 1 N).filter (fun n => a ∣ n ∧ b ∣ n+h)).card ≤ N/(a.lcm b)+1 := by
  let m := a.lcm b
  have hm : 0 < m := Nat.lcm_pos ha hb
  let S := (Finset.Icc 1 N).filter (fun n => a ∣ n ∧ b ∣ n+h)
  have he (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (hh : u/m = v/m) : u ≤ v := by
    obtain ⟨_,hau,hbu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,hav,hbv⟩ := Finset.mem_filter.mp hv
    have hdiv : m ∣ u-v :=
      Nat.lcm_dvd (Nat.dvd_sub hau hav) (by rw [show u-v = u+h-(v+h) by omega]; exact Nat.dvd_sub hbu hbv)
    have h1 := Nat.lt_mul_div_succ u hm
    rw [hh,Nat.mul_add,Nat.mul_one,Nat.mul_comm m (v/m)] at h1
    by_contra! hlt
    have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
    have h3 := Nat.div_mul_le_self v m
    omega
  rw [← Finset.card_range (N/m+1)]
  apply Finset.card_le_card_of_injOn (fun n => n/m)
  · intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
  · intro u hu v hv heq
    exact Nat.le_antisymm (he u v hu hv heq) (he v u hv hu heq.symm)

/-- Only gcds dividing the positive shift can occur in the two congruences. -/
private theorem shifted_lcm_sum (V h : ℕ) (hh : 0 < h) :
    (∑ a ∈ Finset.Icc 1 V, ∑ b ∈ Finset.Icc 1 V,
      if a.gcd b ∣ h then (a.lcm b : ℝ)⁻¹ else 0) ≤
        (1+Real.log h)*(1+Real.log V)^2 := by
  let S := Finset.Icc 1 V
  let P := (S ×ˢ S).filter fun z => z.1.gcd z.2 ∣ h
  let T := Finset.Icc 1 h ×ˢ (S ×ˢ S)
  let w := fun t : ℕ × ℕ × ℕ => (t.1 : ℝ)⁻¹*(t.2.1 : ℝ)⁻¹*(t.2.2 : ℝ)⁻¹
  have hsub : P.image gcdCoordinates ⊆ T := by
    intro t ht
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hab,hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
    have hg' := Nat.gcd_pos_of_pos_left b ha₁
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg',Nat.le_of_dvd hh hg⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,(Nat.div_le_self a _).trans ha₂⟩,
        Finset.mem_Icc.mpr ⟨?_,(Nat.div_le_self b _).trans hb₂⟩⟩⟩
    · exact (Nat.one_le_div_iff hg').2 (Nat.gcd_le_left b ha₁)
    · exact (Nat.one_le_div_iff hg').2 (Nat.gcd_le_right a hb₁)
  have hsum : (∑ a ∈ S, ∑ b ∈ S, if a.gcd b ∣ h then (a.lcm b : ℝ)⁻¹ else 0) =
      ∑ t ∈ P.image gcdCoordinates, w t := by
    rw [Finset.sum_image (fun _ _ _ _ he => gcdCoordinates_injective he)]
    unfold P
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [lcm_gcdCoordinates (Finset.mem_Icc.mp ha).1]
    simp [w,gcdCoordinates,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
  rw [hsum]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => by unfold w; positivity)).trans
  have harm (N : ℕ) : (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ≤ 1+Real.log N := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log N
  apply le_trans _ (mul_le_mul (harm h) (pow_le_pow_left₀ (by positivity) (harm V) 2)
    (sq_nonneg _) (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ h by exact_mod_cast hh)]))
  simp only [T,S,w,Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul]
  exact le_of_eq (by ring)

private theorem shifted_pair_bound {N h a b : ℕ} (ha : a ∈ Finset.Icc 1 N.sqrt)
    (hb : b ∈ Finset.Icc 1 N.sqrt) :
    (∑ n ∈ Finset.Icc 1 (N-h),
      (if a ∣ n then (1 : ℝ) else 0)*(if b ∣ n+h then (1 : ℝ) else 0)) ≤
      2*N*(if a.gcd b ∣ h then (a.lcm b : ℝ)⁻¹ else 0) := by
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
  by_cases hg : a.gcd b ∣ h
  · rw [ite_eq_left hg]
    let m := a.lcm b
    have hp : 0 < m := Nat.lcm_pos ha₁ hb₁
    have hm : m ≤ N := (Nat.le_of_dvd (Nat.mul_pos ha₁ hb₁)
      (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))).trans
        ((Nat.mul_le_mul ha₂ hb₂).trans (Nat.sqrt_le N))
    have he (n : ℕ) : (if a ∣ n then (1 : ℝ) else 0)*(if b ∣ n+h then (1 : ℝ) else 0) =
        if a ∣ n ∧ b ∣ n+h then (1 : ℝ) else 0 := by split_ifs <;> simp_all
    simp_rw [he]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    apply (Nat.cast_le.mpr (shifted_count (N-h) h a b ha₁ hb₁)).trans
    rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < m)]
    exact_mod_cast (show ((N-h)/m+1)*m ≤ 2*N by
      rw [Nat.add_mul,one_mul]
      have ht := Nat.div_mul_le_self (N-h) m
      omega)
  · rw [ite_eq_right hg,mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro n _
    by_cases han : a ∣ n
    · have hbn : ¬ b ∣ n+h := fun hb' => hg ((Nat.dvd_add_iff_right
        ((Nat.gcd_dvd_left a b).trans han)).2 ((Nat.gcd_dvd_right a b).trans hb'))
      simp [hbn]
    simp [han]

/-- A positive shift costs at most one logarithm of the shift and two of
the cutoff. Both divisor arguments lie in the same initial segment. -/
theorem shifted_divisor_correlation {N h : ℕ} (hN : 1 ≤ N) (hh : 0 < h) :
    (∑ n ∈ Finset.Icc 1 (N-h), (n.divisors.card : ℝ)*((n+h).divisors.card : ℝ)) ≤
      8*N*(1+Real.log h)*(1+Real.log N)^2 := by
  let S := Finset.Icc 1 N.sqrt
  let f := fun (a n : ℕ) => if a ∣ n then (1 : ℝ) else 0
  have ht (n : ℕ) (hn : n ∈ Finset.Icc 1 (N-h)) :
      (n.divisors.card : ℝ)*((n+h).divisors.card : ℝ) ≤
        4*(∑ a ∈ S, ∑ b ∈ S, f a n*f b (n+h)) := by
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    apply (mul_le_mul (small_divisors hn₁ (by omega : n ≤ N))
      (small_divisors (by omega : 0 < n+h) (by omega : n+h ≤ N)) (by positivity)
        (by positivity)).trans_eq
    simp only [S,f,← Finset.mul_sum,← Finset.sum_mul]
    ring
  apply (Finset.sum_le_sum ht).trans
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hstep (a : ℕ) (ha : a ∈ S) :
      (∑ n ∈ Finset.Icc 1 (N-h), ∑ b ∈ S, f a n*f b (n+h)) ≤
        2*N*(∑ b ∈ S, if a.gcd b ∣ h then (a.lcm b : ℝ)⁻¹ else 0) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ hb => shifted_pair_bound ha hb
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by norm_num : (0 : ℝ) ≤ 4)).trans
  rw [← Finset.mul_sum]
  have hp : (1 : ℝ) ≤ N.sqrt := by exact_mod_cast (Nat.le_sqrt.mpr (by simpa using hN) : 1 ≤ N.sqrt)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hp)
    (by exact_mod_cast Nat.sqrt_le_self N : (N.sqrt : ℝ) ≤ N)
  have he := (shifted_lcm_sum N.sqrt h hh).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg hp])
      (add_le_add_right hlog 1) 2) (by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ h by exact_mod_cast hh)]))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : (0 : ℝ) ≤ 2*N)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
  ring

end Legendre.Density.Moment
