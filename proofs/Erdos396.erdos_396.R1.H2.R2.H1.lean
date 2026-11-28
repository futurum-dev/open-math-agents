import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2
-- Credit: @futurum-dev

/-! Kummer's theorem for the central binomial coefficient: the exponent of p in C(2n, n) is the number
of carries, that is the number of j with p^j at most twice the residue of n modulo p^j. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 := by
  intro p n hp
  have h := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1) hp
    (by rw [← two_mul]; exact Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, h]
  apply le_of_eq
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
  omega
