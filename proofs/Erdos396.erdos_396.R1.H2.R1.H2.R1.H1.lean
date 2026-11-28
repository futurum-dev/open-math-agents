import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! With M = 2431 * 18! and n + 1 = M (t + 1): every prime power dividing 18! divides n + 1, so Kummer's
theorem gives 18! | C(2n, n). Each M / (i + 1) is divisible by 2 * 3 * 5 * 7 * 11 * 13 * 17, so each
q i is -1 modulo every prime up to 18, hence coprime to 18!. Finally (i + 1) (q i + 1) = (j + 1) (q j + 1),
so a common prime of q i and q j divides j - i, is at most 17, and divides 18!: impossible. -/

namespace OMA396Window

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

lemma small_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 18) : p ∣ 510510 := by
  interval_cases p <;> first | decide | (exfalso; revert hp; norm_num)

lemma quot (i : ℕ) (hi : i < 18) :
    510510 ∣ 2431 * Nat.factorial 18 / (i + 1) ∧ 0 < 2431 * Nat.factorial 18 / (i + 1) := by
  interval_cases i <;> decide

lemma coprime_fac (c s : ℕ) (hc : 510510 ∣ c) (hc0 : 0 < c) (hs : 0 < s) :
    Nat.Coprime (Nat.factorial 18) (c * s - 1) := by
  apply Nat.coprime_of_dvd
  intro p hp hp18 hpq
  have hle : p ≤ 18 := (Nat.Prime.dvd_factorial hp).mp hp18
  have hpc : p ∣ c * s := ((small_prime p hp hle).trans hc).mul_right s
  have hpos : 0 < c * s := Nat.mul_pos hc0 hs
  have h1 : p ∣ c * s - (c * s - 1) := Nat.dvd_sub hpc hpq
  have h2 : c * s - (c * s - 1) = 1 := by omega
  rw [h2] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

lemma pair (M s i j : ℕ) (hM : M = 2431 * Nat.factorial 18) (hs : 0 < s) (hi : i < 18)
    (hj : j < 18) (hij : i < j) : Nat.Coprime (M / (i + 1) * s - 1) (M / (j + 1) * s - 1) := by
  have hdi : (i + 1) ∣ M := by
    rw [hM]; exact (Nat.dvd_factorial (Nat.succ_pos i) (by omega)).mul_left _
  have hdj : (j + 1) ∣ M := by
    rw [hM]; exact (Nat.dvd_factorial (Nat.succ_pos j) (by omega)).mul_left _
  have ha : (i + 1) * (M / (i + 1)) = M := Nat.mul_div_cancel' hdi
  have hb : (j + 1) * (M / (j + 1)) = M := Nat.mul_div_cancel' hdj
  obtain ⟨hqi, hpi⟩ := quot i hi
  obtain ⟨hqj, hpj⟩ := quot j hj
  rw [← hM] at hqi hpi hqj hpj
  have hcop := coprime_fac (M / (i + 1)) s hqi hpi hs
  have hX : 0 < M / (i + 1) * s := Nat.mul_pos hpi hs
  have hY : 0 < M / (j + 1) * s := Nat.mul_pos hpj hs
  have e0 : (i + 1) * (M / (i + 1) * s) = (j + 1) * (M / (j + 1) * s) := by
    rw [← mul_assoc, ← mul_assoc, ha, hb]
  have e1 : (i + 1) * (M / (i + 1) * s - 1) + (i + 1) = (i + 1) * (M / (i + 1) * s) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have e2 : (j + 1) * (M / (j + 1) * s - 1) + (j + 1) = (j + 1) * (M / (j + 1) * s) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have e3 : (i + 1) * (M / (i + 1) * s - 1) = (j + 1) * (M / (j + 1) * s - 1) + (j - i) := by
    omega
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have d1 : p ∣ (i + 1) * (M / (i + 1) * s - 1) := Dvd.dvd.mul_left h1 _
  have d2 : p ∣ (j + 1) * (M / (j + 1) * s - 1) := Dvd.dvd.mul_left h2 _
  rw [e3] at d1
  have d3 : p ∣ j - i := (Nat.dvd_add_right d2).mp d1
  have hle : p ≤ j - i := Nat.le_of_dvd (by omega) d3
  have hp18 : p ∣ Nat.factorial 18 := (Nat.Prime.dvd_factorial hp).mpr (by omega)
  have hg : p ∣ Nat.gcd (Nat.factorial 18) (M / (i + 1) * s - 1) := Nat.dvd_gcd hp18 h1
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  exact hp.one_lt.ne' (Nat.dvd_one.mp hg)

theorem core (M t : ℕ) (hM : M = 2431 * Nat.factorial 18) :
    Nat.factorial 18 ∣ (M * (t + 1) - 1).centralBinom ∧
    (∀ i ∈ Finset.range 18, Nat.Coprime (Nat.factorial 18) (M / (i + 1) * (t + 1) - 1)) ∧
    Set.Pairwise (↑(Finset.range 18) : Set ℕ)
      (Nat.Coprime.onFun (fun i : ℕ => M / (i + 1) * (t + 1) - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hMpos : 2 ≤ M := by
      rw [hM]
      have := Nat.factorial_pos 18
      omega
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have hn1 : M * (t + 1) - 1 + 1 = M * (t + 1) := by omega
    have h18 : Nat.factorial 18 ∣ M * (t + 1) - 1 + 1 := by
      rw [hn1, hM]; exact (Dvd.intro_left _ rfl).mul_right _
    rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero 18) (Nat.centralBinom_ne_zero _)]
    refine Finsupp.le_def.mpr fun p => ?_
    by_cases hp : p.Prime
    · exact carries hp (by omega) ((Nat.ordProj_dvd _ p).trans h18)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro i hi
    obtain ⟨hq, hpos⟩ := quot i (Finset.mem_range.mp hi)
    rw [← hM] at hq hpos
    exact coprime_fac _ _ hq hpos (Nat.succ_pos t)
  · intro i hi j hj hne
    have hi' : i < 18 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < 18 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    show Nat.Coprime (M / (i + 1) * (t + 1) - 1) (M / (j + 1) * (t + 1) - 1)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact pair M (t + 1) i j hM (Nat.succ_pos t) hi' hj' h
    · exact (pair M (t + 1) j i hM (Nat.succ_pos t) hj' hi' h).symm

end OMA396Window

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H1 :=
  fun t => OMA396Window.core _ t rfl
