import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Put v = padicValNat p (n - i). If L <= v then p^L divides n - i and n + 1, hence i + 1 < p^L, impossible; so
v < L. As p^L divides n + 1, the lowest L base-p digits of n all equal p - 1 >= p / 2, and L - 1 <= log_p n, so
the positions j = 1, ..., L all lie in the filtered set, whose size is therefore at least L > v. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro n p L i hp hin hiL hdvd
  have hp2 := hp.two_le
  haveI := Fact.mk hp
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hiL
    · exact h
  have hv : padicValNat p (n - i) < L := by
    by_contra hc
    push_neg at hc
    have h1 : p ^ L ∣ n - i := (pow_dvd_pow p hc).trans pow_padicValNat_dvd
    have h2 : p ^ L ∣ (n + 1) - (n - i) := Nat.dvd_sub hdvd h1
    have h3 : (n + 1) - (n - i) = i + 1 := by omega
    rw [h3] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hq
    · exact h
  refine le_trans ?_ (Finset.card_le_card (s := Finset.Ico 1 (L + 1)) ?_)
  · rw [Nat.card_Ico]; omega
  intro j hj
  have hj' := Finset.mem_Ico.mp hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm : m < L := by omega
  rw [Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
  have hP : 0 < p ^ m := pow_pos (by omega) m
  have hsplit : p ^ L = p ^ m * (p * p ^ (L - m - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hB : 0 < p ^ (L - m - 1) * q := Nat.mul_pos (pow_pos (by omega) _) hq0
  obtain ⟨B', hB'⟩ : ∃ B', p ^ (L - m - 1) * q = B' + 1 := ⟨p ^ (L - m - 1) * q - 1, by omega⟩
  have hn : n + 1 = p ^ m * (p * (B' + 1)) := by rw [hq, hsplit, ← hB']; ring
  have e0 : p * B' + (p - 1) + 1 = p * (B' + 1) := by rw [Nat.mul_succ]; omega
  have e : (p * B' + (p - 1) + 1) * p ^ m = n + 1 := by rw [hn, e0]; ring
  have e2 : (p * B' + (p - 1) + 1) * p ^ m = (p * B' + (p - 1)) * p ^ m + p ^ m := by ring
  have hdivv : n / p ^ m = p * B' + (p - 1) := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have hmlog : m ≤ Nat.log p n := by
      apply Nat.le_log_of_pow_le (by omega)
      have h2 : 2 ≤ p * (B' + 1) := le_trans hp2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have h3 : p ^ m * 2 ≤ p ^ m * (p * (B' + 1)) := Nat.mul_le_mul_left _ h2
      omega
    omega
  · rw [hdivv, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
