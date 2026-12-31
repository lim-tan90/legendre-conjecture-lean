/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.SymmetricDensity

/-!
# Finite summation of density bounds

Remove the leftmost zero at each step. For a remaining multiplicity M and
removed multiplicity m, the cost m/(1+M) is at most the decrease in log(1+M).
This avoids choosing a mesh of real parts and works for repeated abscissas.
-/
@[expose] public section
namespace Legendre.Zeta
open Complex Set

theorem sum_le_log_of_minimum_bound {α : Type*} (S : Finset α) (r m w : α → ℝ)
    (hm : ∀ a, 0 ≤ m a) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ A ⊆ S, ∀ a ∈ A, (∀ b ∈ A, r a ≤ r b) →
      w a * (1 + ∑ b ∈ A, m b) ≤ B) :
    ∑ a ∈ S, m a * w a ≤ B * Real.log (1 + ∑ a ∈ S, m a) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image r hne
    have hrest := ih (S.erase a) (Finset.erase_ssubset ha)
      (fun A hA => hb A (hA.trans (Finset.erase_subset _ _)))
    let u := 1 + ∑ b ∈ S.erase a, m b
    have hu : 0 < u := by
      have hp := Finset.sum_nonneg (s := S.erase a) (fun b _ => hm b)
      dsimp [u]
      linarith
    have hv := add_pos_of_pos_of_nonneg hu (hm a)
    have he : 1 + ∑ b ∈ S, m b = u + m a := by
      rw [← Finset.add_sum_erase S m ha]
      dsimp [u]
      ring
    have h := hb S (Finset.Subset.refl S) a ha hmin
    rw [he] at h
    have hl : m a / (u + m a) ≤ Real.log (u + m a) - Real.log u := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
      rw [Real.log_div hu.ne' hv.ne'] at hlog
      have hone : u / (u + m a) + m a / (u + m a) = 1 := by
        rw [← add_div, div_self hv.ne']
      linarith
    rw [he, ← Finset.add_sum_erase S (fun b => m b * w b) ha]
    have ha' : m a * w a ≤ B * (Real.log (u + m a) - Real.log u) := by
      calc
        _ ≤ m a * (B / (u + m a)) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hv).mpr h) (hm a)
        _ = B * (m a / (u + m a)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hB
    change _ ≤ B * Real.log u at hrest
    linarith only [ha',hrest]

/-- A positive majorant for one plus the two-sided count. -/
noncomputable def symmetricCountMajorant (σ T : ℝ) : ℝ :=
  1 + (2 * (zeroDensityCount σ T : ℝ) +
    ∑ s ∈ (symmetricZeros_finite 0).toFinset, (zeroMultiplicity s : ℝ))

theorem one_add_sum_multiplicity_le {σ T : ℝ} (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ symmetricZeros T ∧ σ ≤ s.re) :
    1 + ∑ s ∈ S, (zeroMultiplicity s : ℝ) ≤ symmetricCountMajorant σ T := by
  unfold symmetricCountMajorant
  apply add_le_add_right
  exact_mod_cast symmetric_density_le S hS

/-- Only the real parts of actual zeros need to be tested. -/
theorem intervalZeroMass_le_of_density {x T B : ℝ} (hx : 0 < x) (hB : 0 ≤ B)
    (hb : ∀ s ∈ symmetricZeros T,
      x ^ (s.re - 1) * symmetricCountMajorant s.re T ≤ B) :
    intervalZeroMass x T ≤ B * Real.log (symmetricCountMajorant 0 T) := by
  let S := (symmetricZeros_finite T).toFinset
  have hs : ∀ s ∈ S, s ∈ symmetricZeros T :=
    fun _ h => (symmetricZeros_finite T).mem_toFinset.mp h
  have ht := one_add_sum_multiplicity_le (σ := 0) S
    (fun s h => ⟨hs s h,(hs s h).1.2.1.le⟩)
  refine le_trans (sum_le_log_of_minimum_bound S Complex.re
    (fun s => (zeroMultiplicity s : ℝ)) (fun s => x ^ (s.re-1))
    (fun _ => Nat.cast_nonneg _) hB ?_)
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ht) hB)
  intro A hA a ha hmin
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx _).le)
    (hb a (hs a (hA ha)))
  exact one_add_sum_multiplicity_le A (fun b h => ⟨hs b (hA h),hmin b h⟩)

end Legendre.Zeta
