/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Legendre.Layer5.PowerMargins
public import Legendre.Layer5.ZeroFreeTransfer

/-! # Transfer from a zero-free region to short intervals -/
@[expose] public section
namespace Legendre.Zeta
open Filter Set

theorem eventually_interval_height (hz : LogLogZeroFree) {a : ℝ} (ha : 0 < a)
    (hau : a < 13/30) :
    ∀ᶠ x : ℝ in atTop, 7 ≤ x^a ∧ x^a+1 ≤ x ∧
      ∀ T ∈ Ioo (x^a) (x^a+1), intervalZeroMass x T ≤ 1/4 := by
  let b := (a+13/30)/2
  have hab : a < b := by unfold b; linarith
  have hbu : b < 13/30 := by unfold b; linarith
  let δ := 13/30-b
  have hd : 0 < δ := by unfold δ; linarith
  have hpow : b*(30/13+δ) ≤ 1 := by
    unfold δ
    nlinarith [sq_nonneg (13/30-b)]
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (eventually_intervalZeroMass_small hz hd (by unfold δ; linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop (max 7 T₀),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop 2] with x hx ht hg
  have hp : 0 < x := by linarith
  obtain ⟨h7,h0⟩ := max_le_iff.mp ht
  have hb : x^a+1 ≤ x^b := by
    rw [Real.rpow_sub hp] at hg
    have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hp a)).mp hg
    linarith
  refine ⟨h7,hb.trans (Real.rpow_le_self_of_one_le hx (by linarith)),fun T hT => ?_⟩
  apply hT₀ T (h0.trans hT.1.le) x
  calc
    _ ≤ (x^b)^(30/13+δ) :=
      Real.rpow_le_rpow (by linarith [hT.1]) (hT.2.le.trans hb) (by linarith)
    _ ≤ x := by rw [← Real.rpow_mul hp.le]; exact Real.rpow_le_self_of_one_le hx hpow

/-- The finite criterion at integer endpoints. Taking the floor of the power
costs less than one, absorbed once the power is at least four. -/
theorem eventually_integer_power_interval (hz : LogLogZeroFree) {θ : ℝ}
    (hθ : 17/30 < θ) (hθu : θ ≤ 1) :
    ∀ᶠ m : ℕ in atTop, HasPrimeIn m ((m : ℝ)^θ) := by
  let a := (1-θ+13/30)/2
  have ha : 0 < a := by unfold a; linarith
  have hau : a < 13/30 := by unfold a; linarith
  have hlo : 1-θ < a := by unfold a; linarith
  let σ := (1+θ+a)/2
  have hs : 1 < σ := by unfold σ; linarith
  have hu : σ ≤ 2 := by unfold σ; linarith
  have hg : σ-a < θ := by unfold σ; linarith
  obtain ⟨C,hC,hf⟩ := exists_interval_prime_criterion
  have he := eventually_interval_contour_small hs hu hC hg
  have hp := eventually_interval_prime_powers_small (by linarith : 1/2 < θ)
  have hw := (tendsto_rpow_atTop (by linarith : 0 < θ)).eventually_ge_atTop 4
  have ht := eventually_interval_height hz ha hau
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (he.and (hp.and (hw.and ht)))] with m hm
  obtain ⟨herr,hprime,h4,h7,hx,hzero⟩ := hm
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  let k := ⌊(m : ℝ)^θ⌋₊
  have hk : (k : ℝ) ≤ (m : ℝ)^θ := Nat.floor_le (by positivity)
  have hk' : (m : ℝ)^θ < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hkm := hk.trans (Real.rpow_le_self_of_one_le hm1 hθu)
  obtain ⟨T,hT,hcrit⟩ := hf _ h7
  have htm : T ≤ (m : ℝ) := by linarith [hT.2]
  have he' := herr T h7 hT.1.le (by linarith)
  have he₁ := he' m htm (by linarith)
  have he₂ := he' (m+k) (by push_cast; linarith) (by push_cast; linarith)
  rw [Nat.cast_add] at he₂
  have hpp := hprime (m+k : ℝ) (by linarith) (by linarith)
  have hz' := mul_le_mul_of_nonneg_right (hzero T hT) (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  obtain ⟨p,pp,pl,pu⟩ := hcrit σ hs m k hm1 (by positivity)
    (by linarith only [he₁,he₂,hpp,hz',h4,hk'])
  exact ⟨p,pp,pl,pu.trans (by linarith)⟩

/-- Passing from an integer endpoint to a real one costs no length:
a prime strictly above the floor is strictly above the real endpoint. -/
theorem hasPrimeInShortInterval_of_integer_power {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ᶠ m : ℕ in atTop, HasPrimeIn m ((m : ℝ)^θ)) :
    HasPrimeInShortInterval θ 1 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨max 1 (M : ℝ),le_max_left _ _,fun x hx => ?_⟩
  obtain ⟨hx1,hxM⟩ := max_le_iff.mp hx
  obtain ⟨p,hp,hl,hu⟩ := hM ⌊x⌋₊ (Nat.le_floor hxM)
  refine ⟨p,hp,?_,?_⟩
  · by_contra! hle
    exact (not_le.mpr (by exact_mod_cast hl : ⌊x⌋₊ < p)) (Nat.le_floor hle)
  · rw [one_mul]
    have hf := Nat.floor_le (by linarith : 0 ≤ x)
    exact hu.trans (add_le_add hf (Real.rpow_le_rpow (by positivity) hf hθ))

/-- Conditional transfer at the Guth–Maynard exponent. The sole input is
the stronger zero-free region, with no assumption on primes or density. -/
theorem guthMaynard_of_logLogZeroFree (hz : LogLogZeroFree) : ShortIntervalStatement (17/30) := by
  intro ε hε
  let θ := min (17/30+ε) (1 : ℝ)
  have hθ : 17/30 < θ := lt_min (by linarith) (by norm_num)
  apply hasPrimeInShortInterval_mono (min_le_left _ _) zero_le_one
  exact hasPrimeInShortInterval_of_integer_power (by linarith : 0 ≤ θ)
    (eventually_integer_power_interval hz hθ (min_le_right _ _))

theorem huxleyPaper_of_logLogZeroFree (hz : LogLogZeroFree) : HuxleyPaper :=
  shortIntervalStatement_mono (by norm_num : (17 : ℝ)/30 ≤ 7/12) (guthMaynard_of_logLogZeroFree hz)

/-- Both normalized Ingham exponents follow by monotonicity. -/
theorem inghamPapers_of_logLogZeroFree (hz : LogLogZeroFree) :
    Ingham58Paper ∧ Ingham577Paper := by
  have h := huxleyPaper_of_logLogZeroFree hz
  exact ⟨shortIntervalStatement_mono (by norm_num : (7:ℝ)/12 ≤ 5/8) h,
    shortIntervalStatement_mono (by norm_num : (7:ℝ)/12 ≤ 577/925) h⟩

end Legendre.Zeta
