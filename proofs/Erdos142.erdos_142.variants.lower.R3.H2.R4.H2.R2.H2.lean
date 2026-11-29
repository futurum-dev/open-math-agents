import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R2
-- Credit: @futurum-dev

/-! Once m >= 1 and c m^eta >= log 4 + C: c m^(1+eta) >= m log 4 + C, so
exp(-c m^(1+eta)) <= 4^(-m) exp(-C), and C exp(-C) <= 1 gives 2^m C exp(-c m^(1+eta)) <= 2^m 4^(-m) = (1/2)^m. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2.H2 := by
  intro C c η hC hc hη
  have hpow : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop ((Real.log 4 + C) / c), Filter.eventually_ge_atTop 1] with m h1 hm1
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have h2 : Real.log 4 + C ≤ c * (m : ℝ) ^ η := by
    rw [div_le_iff₀ hc] at h1; linarith
  have hsplit : (m : ℝ) ^ (1 + η) = m * (m : ℝ) ^ η := by
    rw [Real.rpow_add hm0, Real.rpow_one]
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h3 : (m : ℝ) * Real.log 4 + C ≤ c * (m : ℝ) ^ (1 + η) := by
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h2 hm0.le, mul_le_mul_of_nonneg_right hm hC.le]
  have hexp : Real.exp (-c * (m : ℝ) ^ (1 + η)) ≤ Real.exp (-((m : ℝ) * Real.log 4)) * Real.exp (-C) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have h4 : Real.exp (-((m : ℝ) * Real.log 4)) = ((4 : ℝ) ^ m)⁻¹ := by
    rw [Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
  have hCe : C * Real.exp (-C) ≤ 1 := by
    have := Real.add_one_le_exp C
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos C)]; linarith
  have h5 : (2 : ℝ) ^ m * ((4 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, one_div, inv_pow]; field_simp
  calc (2 : ℝ) ^ m * (C * Real.exp (-c * (m : ℝ) ^ (1 + η)))
      ≤ (2 : ℝ) ^ m * (C * (((4 : ℝ) ^ m)⁻¹ * Real.exp (-C))) := by
        rw [← h4]; gcongr
    _ = (2 : ℝ) ^ m * ((4 : ℝ) ^ m)⁻¹ * (C * Real.exp (-C)) := by ring
    _ ≤ (2 : ℝ) ^ m * ((4 : ℝ) ^ m)⁻¹ * 1 := by gcongr
    _ = (1 / 2 : ℝ) ^ m := by rw [mul_one, h5]
