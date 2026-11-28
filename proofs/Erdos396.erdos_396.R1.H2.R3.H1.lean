import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3
-- Credit: @futurum-dev

/-! Prime by prime: the exponent of p in n (n-1) ... (n-k) is the sum of the exponents of the factors,
and the exponent of p in C(2n, n) is the Kummer carry count. For p at most k the comparison is the
first hypothesis. For p larger than k at most one factor n - i is divisible by p (two of them would
differ by less than p), so the sum reduces to a single term and the second hypothesis applies. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3.H1 := by
  intro k n hkn hsmall hlarge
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
    have hset : (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)
        = (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      ext j
      simp only [Finset.mem_filter, two_mul]
    rw [key1, Nat.centralBinom_eq_two_mul_choose, two_mul, key2, hset]
    by_cases hpk : p ≤ k
    · exact hsmall p hp hpk
    · have hkp : k < p := by omega
      by_cases hex : ∃ i0, i0 ≤ k ∧ p ∣ n - i0
      · obtain ⟨i0, hi0, hdvd⟩ := hex
        have hsingle : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
            = padicValNat p (n - i0) := by
          apply Finset.sum_eq_single i0
          · intro j hj hne'
            have hj' := Finset.mem_range.mp hj
            apply padicValNat.eq_zero_of_not_dvd
            intro hdj
            rcases Nat.lt_or_gt_of_ne hne' with h | h
            · have h1 : p ∣ (n - j) - (n - i0) := Nat.dvd_sub hdj hdvd
              have h2 : (n - j) - (n - i0) = i0 - j := by omega
              rw [h2] at h1
              have := Nat.le_of_dvd (by omega) h1
              omega
            · have h1 : p ∣ (n - i0) - (n - j) := Nat.dvd_sub hdvd hdj
              have h2 : (n - i0) - (n - j) = j - i0 := by omega
              rw [h2] at h1
              have := Nat.le_of_dvd (by omega) h1
              omega
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hsingle]
        exact hlarge p hp hkp i0 hi0 hdvd
      · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj' := Finset.mem_range.mp hj
          apply padicValNat.eq_zero_of_not_dvd
          intro hdj
          exact hex ⟨j, by omega, hdj⟩
        rw [hzero]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
