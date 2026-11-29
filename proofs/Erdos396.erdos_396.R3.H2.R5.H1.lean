import OMAReductions.R_Erdos396_erdos_396_R3_H2_R5
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R5.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R5
-- Credit: @futurum-dev

/-! The map r -> r + 1 injects the digit positions into the carry positions: n mod p^(r+1) =
n mod p^r + p^r d with d the r-th base-p digit of n, so p <= 2 d gives p^(r+1) <= 2 (n mod p^(r+1)). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R5.H1 := by
  intro p n hp
  apply Finset.card_le_card_of_injOn (· + 1)
  · intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    have hr3 := Finset.mem_range.mp hr1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le r), Nat.succ_lt_succ hr3⟩, ?_⟩)
    show p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))
    rw [Nat.mod_pow_succ, pow_succ]
    have h3 := Nat.mul_le_mul_left (p ^ r) hr2
    nlinarith [Nat.zero_le (n % p ^ r)]
  · intro a _ b _ h
    have h' : a + 1 = b + 1 := h
    omega
