import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2
-- Credit: @futurum-dev

/-! Take M = (B!)^e with e = (k+2)^2. For a prime p at most B, p^e divides n + 1 = M (t + 1), so
adding n to itself in base p produces at least e carries (Kummer), while each of the k + 1 factors
n - i of the descending factorial has p-adic valuation at most k + 1, because a higher power of p
dividing both n - i and n + 1 would divide i + 1. -/

namespace OMA396Smooth

lemma carries {p a n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (h : p ^ a ∣ n + 1) :
    a ≤ (Nat.centralBinom n).factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  have hsub : Finset.Icc 1 a ⊆
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro j hj
    obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
    have hdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans h
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    have hlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    have h2 : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
    obtain ⟨c, hc⟩ := hdvd
    have hmod : n % p ^ j = p ^ j - 1 := by
      rcases c with _ | c
      · simp at hc
      · have hn' : n = (p ^ j - 1) + p ^ j * c := by
          rw [Nat.mul_succ] at hc
          omega
        rw [hn', Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
    rw [hmod]
    omega
  simpa using Finset.card_le_card hsub

lemma factor_val {p k n i : ℕ} (hp : p.Prime) (hi : i ≤ k) (hin : i < n)
    (h : p ^ (k + 2) ∣ n + 1) : padicValNat p (n - i) ≤ k + 1 := by
  by_contra hc
  push Not at hc
  have h1 : p ^ (k + 2) ∣ n - i := (pow_dvd_pow p (by omega)).trans pow_padicValNat_dvd
  have h2 : p ^ (k + 2) ∣ (n + 1) - (n - i) := Nat.dvd_sub h h1
  have h3 : (n + 1) - (n - i) = i + 1 := by omega
  rw [h3] at h2
  have h4 : p ^ (k + 2) ≤ i + 1 := Nat.le_of_dvd (by omega) h2
  have h5 : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
  have h6 : 2 ^ (k + 2) ≤ p ^ (k + 2) := Nat.pow_le_pow_left hp.two_le _
  omega

end OMA396Smooth

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := by
  intro k B hB hkB
  have hfac : 2 ≤ B.factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ B.factorial := Nat.factorial_le hB
  have hM : k + 1 < B.factorial ^ ((k + 2) * (k + 2)) := by
    have h1 : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 2) ≤ 2 ^ ((k + 2) * (k + 2)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : 2 ^ ((k + 2) * (k + 2)) ≤ B.factorial ^ ((k + 2) * (k + 2)) :=
      Nat.pow_le_pow_left hfac _
    omega
  refine ⟨B.factorial ^ ((k + 2) * (k + 2)), hM, ?_, ?_⟩
  · intro p hp hpM
    exact (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow hpM)
  · intro t p hp hpB n
    have hpe : p ^ ((k + 2) * (k + 2)) ∣ B.factorial ^ ((k + 2) * (k + 2)) :=
      pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp).mpr hpB) _
    have hMt : B.factorial ^ ((k + 2) * (k + 2)) ≤ B.factorial ^ ((k + 2) * (k + 2)) * (t + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have hn1 : n + 1 = B.factorial ^ ((k + 2) * (k + 2)) * (t + 1) := by
      show B.factorial ^ ((k + 2) * (k + 2)) * (t + 1) - 1 + 1 = _
      omega
    have hnk : k + 1 ≤ n := by omega
    have hdiv : p ^ ((k + 2) * (k + 2)) ∣ n + 1 := by
      rw [hn1]; exact Dvd.dvd.mul_right hpe _
    have hdiv2 : p ^ (k + 2) ∣ n + 1 :=
      (pow_dvd_pow p (Nat.le_mul_of_pos_right _ (by omega))).trans hdiv
    have key1 : (n.descFactorial (k + 1)).factorization p
        = ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
        have := Finset.mem_range.mp hi
        omega), Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
    have key2 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
        ≤ ∑ _i ∈ Finset.range (k + 1), (k + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact OMA396Smooth.factor_val hp (by omega) (by omega) hdiv2
    have key3 : ∑ _i ∈ Finset.range (k + 1), (k + 1) = (k + 1) * (k + 1) := by simp
    have key4 : (k + 1) * (k + 1) ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
    have key5 := OMA396Smooth.carries hp (by omega : 1 ≤ n) hdiv
    omega
