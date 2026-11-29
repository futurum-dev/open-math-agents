import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R40.H4.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H4.R2
-- Credit: @futurum-dev

/-! Fix delta and J >= 2 beyond which delta < j f j forces 4 f j <= f (j / 2). For such a bad j >= J the quantity
(j + 1)^2 f j does not decrease when j is halved ((2 (j/2) + 2)^2 >= (j + 1)^2), and j / 2 is bad again
(4 (j/2) >= j). Halving until the index drops below J gives (j + 1)^2 f j <= J^2, which contradicts
delta < j f j as soon as j >= J^2 / delta. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2.H2 := by
  intro f hf hrec δ hδ
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp (hrec δ hδ)
  obtain ⟨J, hJ2, hJ⟩ : ∃ J : ℕ, 2 ≤ J ∧ ∀ j ≥ J, δ < (j : ℝ) * f j → 4 * f j ≤ f (j / 2) :=
    ⟨max J0 2, le_max_right _ _, fun j hj => hJ0 j (le_trans (le_max_left _ _) hj)⟩
  have key : ∀ j : ℕ, J ≤ j → δ < (j : ℝ) * f j →
      ∃ j' < J, ((j : ℝ) + 1) ^ 2 * f j ≤ ((j' : ℝ) + 1) ^ 2 * f j' := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hbad
      have h4 := hJ j hj hbad
      have hf0 := (hf j).1
      have h0 : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hhalf : (j : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) + 1 := by
        have : j ≤ 2 * (j / 2) + 1 := by omega
        exact_mod_cast this
      have hstep : ((j : ℝ) + 1) ^ 2 * f j ≤ (((j / 2 : ℕ) : ℝ) + 1) ^ 2 * f (j / 2) := by
        calc ((j : ℝ) + 1) ^ 2 * f j ≤ (2 * ((j / 2 : ℕ) : ℝ) + 2) ^ 2 * f j := by
              apply mul_le_mul_of_nonneg_right _ hf0
              apply pow_le_pow_left₀ (by positivity)
              linarith
          _ = (((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (4 * f j) := by ring
          _ ≤ (((j / 2 : ℕ) : ℝ) + 1) ^ 2 * f (j / 2) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
      rcases Nat.lt_or_ge (j / 2) J with hlt | hge
      · exact ⟨j / 2, hlt, hstep⟩
      · have hbad' : δ < ((j / 2 : ℕ) : ℝ) * f (j / 2) := by
          have h2 : (j : ℝ) ≤ 4 * ((j / 2 : ℕ) : ℝ) := by
            have : j ≤ 4 * (j / 2) := by omega
            exact_mod_cast this
          calc δ < (j : ℝ) * f j := hbad
            _ ≤ 4 * ((j / 2 : ℕ) : ℝ) * f j := mul_le_mul_of_nonneg_right h2 hf0
            _ = ((j / 2 : ℕ) : ℝ) * (4 * f j) := by ring
            _ ≤ ((j / 2 : ℕ) : ℝ) * f (j / 2) := mul_le_mul_of_nonneg_left h4 h0
        obtain ⟨j', hj', hle⟩ := ih (j / 2) (by omega) hge hbad'
        exact ⟨j', hj', hstep.trans hle⟩
  obtain ⟨K, hK⟩ := exists_nat_ge ((J : ℝ) ^ 2 / δ)
  filter_upwards [Filter.eventually_ge_atTop (max J K)] with j hj
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨j', hj', hle⟩ := key j (le_trans (le_max_left _ _) hj) hcon
  have hjK : (K : ℝ) ≤ j := by exact_mod_cast le_trans (le_max_right _ _) hj
  have h1 : ((j' : ℝ) + 1) ^ 2 * f j' ≤ (J : ℝ) ^ 2 := by
    have hjJ : ((j' : ℝ) + 1) ≤ J := by exact_mod_cast Nat.succ_le_of_lt hj'
    calc ((j' : ℝ) + 1) ^ 2 * f j' ≤ ((j' : ℝ) + 1) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (hf j').2 (by positivity)
      _ ≤ (J : ℝ) ^ 2 := by
          rw [mul_one]
          exact pow_le_pow_left₀ (by positivity) hjJ 2
  have hJK : (J : ℝ) ^ 2 ≤ δ * j := by
    rw [div_le_iff₀ hδ] at hK
    nlinarith
  have hf0 := (hf j).1
  have hjpos : (0 : ℝ) < j := by
    have : 2 ≤ j := le_trans hJ2 (le_trans (le_max_left _ _) hj)
    exact_mod_cast (by omega : 0 < j)
  have h3 : δ * j < (j : ℝ) * f j * j := mul_lt_mul_of_pos_right hcon hjpos
  have h4 : (j : ℝ) * f j * j ≤ ((j : ℝ) + 1) ^ 2 * f j := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * j + 1) hf0]
  linarith
