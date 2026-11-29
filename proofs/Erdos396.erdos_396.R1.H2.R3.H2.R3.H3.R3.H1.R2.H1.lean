import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R2
-- Credit: @futurum-dev

/-! Prefix carry sum. Put v = padicValNat p (n - i) >= 1; p ^ v divides n - i < 2 n, so v <= log_p (2 n) and the sum
splits at v. For 1 <= j <= v write n = i + p ^ j * q with i < p <= p ^ j: then n / p ^ j = q and
(2 n) / p ^ j = (2 i) / p ^ j + 2 q, so the j-th term is (2 i) / p ^ j, which is (2 i) / p for j = 1 and 0 for
j >= 2 because 2 i < 2 p <= p ^ 2. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2.H1 := by
  intro p k n i hp hkp hik hkn hdvd
  have hp2 : 2 ≤ p := hp.two_le
  haveI := Fact.mk hp
  have hni : n - i ≠ 0 := by omega
  have hv1 : 1 ≤ padicValNat p (n - i) := one_le_padicValNat_of_dvd hni hdvd
  have hpv : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
  generalize padicValNat p (n - i) = v at hv1 hpv ⊢
  have hvL : v ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le (by omega)
    have := Nat.le_of_dvd (by omega) hpv
    omega
  have hterm : ∀ j, 1 ≤ j → j ≤ v →
      (2 * n) / p ^ j - 2 * (n / p ^ j) = if j = 1 then (2 * i) / p else 0 := by
    intro j hj1 hjv
    have hpj : p ^ j ∣ n - i := (pow_dvd_pow p hjv).trans hpv
    obtain ⟨q, hq⟩ := hpj
    have hn : n = i + p ^ j * q := by omega
    have hpjpos : 0 < p ^ j := pow_pos (by omega) j
    have hpp : p ≤ p ^ j := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj1
    have hip : i < p ^ j := by omega
    have e1 : n / p ^ j = q := by
      rw [hn, Nat.add_mul_div_left _ _ hpjpos, Nat.div_eq_of_lt hip, zero_add]
    have e2 : (2 * n) / p ^ j = (2 * i) / p ^ j + 2 * q := by
      have h2 : 2 * n = 2 * i + p ^ j * (2 * q) := by rw [hn]; ring
      rw [h2, Nat.add_mul_div_left _ _ hpjpos]
    rw [e1, e2, Nat.add_sub_cancel]
    split_ifs with h1
    · subst h1; rw [pow_one]
    · apply Nat.div_eq_of_lt
      have h3 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 * p ≤ p ^ 2 := by nlinarith
      omega
  have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), f j =
      ∑ j ∈ Finset.Icc 1 v, f j + ∑ j ∈ Finset.Icc (v + 1) (Nat.log p (2 * n)), f j := by
    intro f
    rw [← Finset.sum_union]
    · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => hterm j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hv1⟩)]
