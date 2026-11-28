import OMAReductions.R_Erdos396_erdos_396_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3
-- Credit: @futurum-dev

/-! Prime by prime comparison: the exponent of p in the descending factorial n (n-1) ... (n-k) is the
sum of the exponents of its factors, and by Kummer's theorem the exponent of p in C(2n, n) is the
number of carries. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3.H1 := by
  intro k n hkn h
  have hne : n.descFactorial (k + 1) ≠ 0 := by
    intro h0
    have := Nat.descFactorial_eq_zero_iff_lt.mp h0
    omega
  rw [← Nat.factorization_le_iff_dvd hne (Nat.centralBinom_ne_zero n)]
  refine Finsupp.le_def.mpr fun p => ?_
  by_cases hp : p.Prime
  · have key1 : (n.descFactorial (k + 1)).factorization p
        = ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
        have := Finset.mem_range.mp hi
        omega), Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
    have key2 := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := 2 * n + 1) hp
      (by have := Nat.log_le_self p (n + n); omega)
    rw [key1, Nat.centralBinom_eq_two_mul_choose, two_mul, key2]
    refine (h p hp).trans (le_of_eq ?_)
    congr 1
    ext j
    simp only [Finset.mem_filter, two_mul]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
