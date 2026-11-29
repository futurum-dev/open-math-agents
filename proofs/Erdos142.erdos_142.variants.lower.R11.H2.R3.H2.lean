import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R11.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R11.H2.R3
-- Credit: @futurum-dev

/-! Olivier's theorem. The partial sums s n are bounded, so they have a supremum L and s N > L - δ/2 for some N.
For j >= 2N, (j + 1 - N) u j <= s (j+1) - s N < δ/2 as u is antitone, and j <= 2 (j + 1 - N), so j u j <= δ. -/

namespace OMAOlivier

lemma olivier (u : ℕ → ℝ) (hu : Antitone u) (h0 : ∀ j, 0 ≤ u j)
    (hC : ∃ C : ℝ, ∀ n, ∑ j ∈ Finset.range n, u j ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) * u j ≤ δ := by
  obtain ⟨C, hC⟩ := hC
  have hbdd : BddAbove (Set.range fun n => ∑ j ∈ Finset.range n, u j) :=
    ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  have hle : ∀ n, ∑ j ∈ Finset.range n, u j ≤ ⨆ n, ∑ j ∈ Finset.range n, u j :=
    fun n => le_ciSup hbdd n
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup
    (show (⨆ n, ∑ j ∈ Finset.range n, u j) - δ / 2 < ⨆ n, ∑ j ∈ Finset.range n, u j by linarith)
  filter_upwards [Filter.eventually_ge_atTop (2 * N)] with j hj
  have h1 : ∑ i ∈ Finset.Ico N (j + 1), u i
      = ∑ i ∈ Finset.range (j + 1), u i - ∑ i ∈ Finset.range N, u i :=
    Finset.sum_Ico_eq_sub _ (by omega)
  have h2 : (Finset.Ico N (j + 1)).card • u j ≤ ∑ i ∈ Finset.Ico N (j + 1), u i :=
    Finset.card_nsmul_le_sum _ _ _ (fun i hi => hu (by have := Finset.mem_Ico.mp hi; omega))
  rw [Nat.card_Ico, nsmul_eq_mul] at h2
  have h3 := hle (j + 1)
  have h4 : ((j + 1 - N : ℕ) : ℝ) = (j : ℝ) + 1 - N := by
    rw [Nat.cast_sub (by omega : N ≤ j + 1)]; push_cast; ring
  rw [h4] at h2
  have hNj : (2 : ℝ) * N ≤ j := by exact_mod_cast hj
  have huj := h0 j
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (j : ℝ) + 2 - 2 * N) huj]

end OMAOlivier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3.H2 :=
  fun u hu h0 => OMAOlivier.olivier u hu h0
