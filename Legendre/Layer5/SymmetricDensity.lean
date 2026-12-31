/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.Layer5.ZeroIncrement
public import Legendre.ZetaGlobalCounting
public import Legendre.PNT.ZetaConj

/-! # Passing from upper-half-plane density to the full Perron zero set -/
@[expose] public section
namespace Legendre.Zeta
open Complex Set
open scoped ComplexConjugate

theorem iteratedDeriv_riemannZeta_conj (n : ℕ) (s : ℂ) :
    iteratedDeriv n riemannZeta (conj s) = conj (iteratedDeriv n riemannZeta s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ← deriv_conj_conj']
    simp only [ih, starRingEnd_self_apply]

theorem zeroMultiplicity_conj {s : ℂ} (hs : s ≠ 1) :
    zeroMultiplicity (conj s) = zeroMultiplicity s := by
  have hc : conj s ≠ 1 := (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hs
  have he (n : ℕ) : n ≤ zeroMultiplicity (conj s) ↔ n ≤ zeroMultiplicity s := by
    rw [← Nat.cast_le (α := ℕ∞), zeroMultiplicity_cast hc,
      ← Nat.cast_le (α := ℕ∞) (m := n) (n := zeroMultiplicity s), zeroMultiplicity_cast hs,
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_off_pole _ hc),
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_off_pole _ hs)]
    simp only [iteratedDeriv_riemannZeta_conj, map_eq_zero]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

/-- Any selection of symmetric zeros to the right of σ is covered by two
copies of the upper count and a fixed finite real-axis term. -/
theorem symmetric_density_le {σ T : ℝ} (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ symmetricZeros T ∧ σ ≤ s.re) :
    ∑ s ∈ S, zeroMultiplicity s ≤ 2 * zeroDensityCount σ T +
      ∑ s ∈ (symmetricZeros_finite 0).toFinset, zeroMultiplicity s := by
  classical
  let A := (zerosRightOf_finite σ T).toFinset
  let B := (symmetricZeros_finite 0).toFinset
  have hs : S ⊆ (A ∪ A.image (conj : ℂ → ℂ)) ∪ B := by
    intro s h
    obtain ⟨⟨hz,ht⟩,hr⟩ := hS s h
    rcases lt_trichotomy 0 s.im with hp | he | hn
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        ((zerosRightOf_finite σ T).mem_toFinset.mpr ⟨⟨hz,hp,(le_abs_self _).trans ht⟩,hr⟩))
    · exact Finset.mem_union_right _ ((symmetricZeros_finite 0).mem_toFinset.mpr
        ⟨hz,by rw [← he,abs_zero]⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨conj s,(zerosRightOf_finite σ T).mem_toFinset.mpr ?_,by simp⟩
      exact ⟨⟨⟨by rw [riemannZeta_conj,hz.1,map_zero],hz.2⟩,by simpa using hn,
        by rw [conj_im]; exact (neg_le_abs _).trans ht⟩,hr⟩
  have hc : ∑ s ∈ A.image (conj : ℂ → ℂ), zeroMultiplicity s = zeroDensityCount σ T := by
    rw [Finset.sum_image (starRingEnd ℂ).injective.injOn]
    apply Finset.sum_congr rfl
    intro s h
    apply zeroMultiplicity_conj
    have hu := ((zerosRightOf_finite σ T).mem_toFinset.mp h).1.2.1
    intro e
    simp [e] at hu
  refine (Finset.sum_le_sum_of_subset hs).trans ((sum_zeroMultiplicity_union_le _ _).trans ?_)
  apply Nat.add_le_add_right
  exact (sum_zeroMultiplicity_union_le _ _).trans (by rw [hc,two_mul]; exact le_rfl)

end Legendre.Zeta
