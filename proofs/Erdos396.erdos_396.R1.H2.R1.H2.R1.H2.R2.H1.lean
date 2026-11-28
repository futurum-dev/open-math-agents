import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2
-- Credit: @futurum-dev

/-! Write r = p + d and g = c d, so g < p, p <= 2 g and 2 g <= r. Then n = c p^2 + (g p + i) with g p + i < p^2,
so n mod p^2 = g p + i >= p^2 / 2; and n = (c - 1) r^2 + (r^2 - g r + i) with r^2 - g r + i < r^2, so
n mod r^2 = r^2 - g r + i >= r^2 / 2. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro i c p r hc hi ⟨hpr, h1, h2, h3⟩
  intro n
  obtain ⟨d, rfl⟩ : ∃ d, r = p + d := ⟨r - p, by omega⟩
  simp only [Nat.add_sub_cancel_left] at h1 h2 h3
  have hn : n = c * p * (p + d) + i := rfl
  clear_value n
  obtain ⟨g, hg⟩ : ∃ g, g = c * d := ⟨_, rfl⟩
  rw [← hg] at h1 h2 h3
  have hg1 : 1 ≤ g := by omega
  constructor
  · have e : n = (g * p + i) + p ^ 2 * c := by rw [hn, hg]; ring
    have hgp : g * p + p ≤ p * p := by nlinarith
    have lt : g * p + i < p ^ 2 := by nlinarith
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    nlinarith
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hsub : g * (p + d) ≤ (p + d) ^ 2 := by nlinarith
    have e : n = ((p + d) ^ 2 - g * (p + d) + i) + (p + d) ^ 2 * c' := by
      rw [hn]
      zify [hsub]
      rw [hg]
      push_cast
      ring
    have hig : i < g * (p + d) := by nlinarith
    have lt : (p + d) ^ 2 - g * (p + d) + i < (p + d) ^ 2 := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    have h4 : 2 * (g * (p + d)) ≤ (p + d) ^ 2 := by nlinarith
    omega
