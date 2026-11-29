import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R48.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R48.H1.R1.H1.R1
-- Credit: @futurum-dev

/-! Let c = ceil(log N) and take s least with (c + 1)^4 <= 2^s, so 2^s < 2 (c + 1)^4. Since
2 (s^C + s + 2)^4 <= 2^s for s >= S0 (an exponential beats a polynomial), either s < S0 or s^C + s + 2 < c + 1;
in both cases s + s^C + 1 <= c once c is large, hence 2^(s + s^C) <= e^(c - 1) <= e^(log N) = N. Also
2^s >= (c + 1)^4 > 2^s0 gives s >= s0. -/

lemma OMA142Scale.polyexp (C : ℕ) : ∃ S0 : ℕ, ∀ s ≥ S0, 2 * (s ^ C + s + 2) ^ 4 ≤ 2 ^ s := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (4 * C + 4) (by norm_num : (1 : ℝ) < 2)
  have h2 := (tendsto_order.1 h).2 (1 / 512) (by norm_num)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max S 1, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  have h3 := hS s (le_trans (le_max_left _ _) hs)
  rw [div_lt_iff₀ (by positivity)] at h3
  have h4 : 512 * s ^ (4 * C + 4) ≤ 2 ^ s := by
    have : (512 : ℝ) * (s : ℝ) ^ (4 * C + 4) ≤ (2 : ℝ) ^ s := by linarith
    exact_mod_cast this
  have h5 : s ^ C ≤ s ^ (C + 1) := Nat.pow_le_pow_right hs1 (by omega)
  have h6 : s ≤ s ^ (C + 1) := Nat.le_self_pow (by omega) s
  have h7 : 1 ≤ s ^ (C + 1) := Nat.one_le_pow _ _ hs1
  have h8 : s ^ C + s + 2 ≤ 4 * s ^ (C + 1) := by omega
  calc 2 * (s ^ C + s + 2) ^ 4 ≤ 2 * (4 * s ^ (C + 1)) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h8 4)
    _ = 512 * s ^ (4 * C + 4) := by ring
    _ ≤ 2 ^ s := h4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1.H2 := by
  intro C s₀
  obtain ⟨S0, hS0⟩ := OMA142Scale.polyexp C
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop ((2 ^ s₀ + S0 ^ C + S0 + 2 : ℕ) : ℝ),
    Filter.eventually_ge_atTop 1] with N hl hN1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl0 : (0 : ℝ) ≤ Real.log (N : ℝ) := le_trans (Nat.cast_nonneg _) hl
  have hc1 : Real.log (N : ℝ) ≤ (⌈Real.log (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈Real.log (N : ℝ)⌉₊ : ℝ) < Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one hl0
  generalize ⌈Real.log (N : ℝ)⌉₊ = c at hc1 hc2 ⊢
  have hcK : 2 ^ s₀ + S0 ^ C + S0 + 2 ≤ c := by exact_mod_cast hl.trans hc1
  have h2s : 1 ≤ 2 ^ s₀ := Nat.one_le_two_pow
  have hx1 : 1 < (c + 1) ^ 4 := Nat.one_lt_pow (by norm_num) (by omega)
  have h1 : (c + 1) ^ 4 ≤ 2 ^ Nat.clog 2 ((c + 1) ^ 4) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 ((c + 1) ^ 4) < 2 * (c + 1) ^ 4 := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hx1
    have hpos : 0 < Nat.clog 2 ((c + 1) ^ 4) := Nat.clog_pos (by norm_num) (by omega)
    obtain ⟨n, hn⟩ : ∃ n, Nat.clog 2 ((c + 1) ^ 4) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn] at hp ⊢
    simp only [Nat.pred_succ] at hp
    rw [pow_succ]
    omega
  generalize Nat.clog 2 ((c + 1) ^ 4) = s at h1 h2
  have h3 : s₀ ≤ s := by
    by_contra hcon
    have h4 : 2 ^ s ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : c + 1 ≤ (c + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have h4 : s + s ^ C + 1 ≤ c := by
    rcases Nat.lt_or_ge s S0 with hlt | hge
    · have := Nat.pow_le_pow_left hlt.le C
      omega
    · have h5 := hS0 s hge
      have h6 : (s ^ C + s + 2) ^ 4 < (c + 1) ^ 4 := by omega
      have h7 := (Nat.pow_lt_pow_iff_left (by norm_num : (4 : ℕ) ≠ 0)).mp h6
      omega
  refine ⟨s, h3, h1, ?_⟩
  rw [← pow_add]
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h5 : ((s + s ^ C : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    have : ((s + s ^ C + 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h4
    push_cast at this ⊢
    linarith
  have h6 : (2 : ℝ) ^ (s + s ^ C) ≤ (N : ℝ) := by
    calc (2 : ℝ) ^ (s + s ^ C) ≤ Real.exp 1 ^ (s + s ^ C) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp (((s + s ^ C : ℕ) : ℝ) * 1) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = N := Real.exp_log hNR
  exact_mod_cast h6
