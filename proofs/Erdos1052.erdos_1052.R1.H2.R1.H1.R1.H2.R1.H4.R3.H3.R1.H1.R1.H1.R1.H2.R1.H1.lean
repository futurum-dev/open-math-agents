import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R1.H1.R1.H2.R1.H1: an odd prime 2 mod 3 dividing 1 + 17 ^ e is the unique q of S with 3 | 1 + q and divides exactly once; the cofactor has only primes 1 mod 3, against 1 + 17 ^ e = 2 mod 3

namespace OMA.P_Erdos1052_kernel17

-- A positive integer all of whose prime factors are 1 mod 3 is 1 mod 3.
theorem mod3one : ∀ m : ℕ, m ≠ 0 → (∀ r, r.Prime → r ∣ m → r % 3 = 1) → m % 3 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hr
    by_cases h1 : m = 1
    · rw [h1]
    have hfp := Nat.minFac_prime h1
    have hd := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hq0 : m / m.minFac ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hd
      exact hm hd.symm
    have hqlt : m / m.minFac < m := Nat.div_lt_self (by omega) hfp.one_lt
    have ha := hr _ hfp (Nat.minFac_dvd m)
    have hb := ih _ hqlt hq0
      (fun r hrp hrd => hr r hrp (hrd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))))
    rw [← hd, Nat.mul_mod, ha, hb]

-- 1 + 17 ^ e is 2 mod 3 and 2 mod 4; an odd prime 2 mod 3 dividing it lies in S and is the unique q with 3 | 1 + q, exactly once;
-- the remaining cofactor has all prime factors 1 mod 3, which contradicts the residue mod 3.
theorem kernel17 : ∀ (u e : ℕ) (S : Finset ℕ), Even e → 0 < e →
    (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17) →
    (∃! q, q ∈ S ∧ 3 ∣ 1 + q) →
    (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → ¬ p ∣ 1 + 17 ^ e := by
  intro u e S he he0 hS hU hbal p hp hp2 hp3 hpd
  obtain ⟨q0, ⟨hq0S, hq03⟩, huniq⟩ := hU
  obtain ⟨k, hk⟩ := he
  have h289 : 17 ^ e = 289 ^ k := by
    rw [hk, ← two_mul, pow_mul]
    norm_num
  have hW3 : (1 + 17 ^ e) % 3 = 2 := by
    have : 289 ^ k % 3 = 1 := by simp [Nat.pow_mod]
    omega
  have hW4 : (1 + 17 ^ e) % 4 = 2 := by
    have : 289 ^ k % 4 = 1 := by simp [Nat.pow_mod]
    omega
  have hB : ∀ r : ℕ, r.Prime → r ≠ 2 → r % 3 = 2 → r ∣ 1 + 17 ^ e → r = q0 := by
    intro r hr hr2 hr3 hrd
    have h1 : r ∣ 2 ^ (4 * u + 1) * 17 ^ e * ∏ q ∈ S, q := by
      rw [← hbal]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hrd _) _
    rcases (Nat.Prime.dvd_mul hr).mp h1 with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
      · have h17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
        subst h17
        exfalso
        obtain ⟨a, ha⟩ : 17 ∣ 17 ^ e := dvd_pow_self 17 he0.ne'
        obtain ⟨b, hb⟩ := hrd
        omega
    · obtain ⟨q, hqS, hrq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hr) _).mp h
      have hrq' := (Nat.prime_dvd_prime_iff_eq hr (hS q hqS).1).mp hrq
      subst hrq'
      exact huniq r ⟨hqS, by omega⟩
  have hpq0 := hB p hp hp2 hp3 hpd
  subst hpq0
  have hp17 : p ≠ 17 := (hS p hq0S).2.2.2
  have hsq : ¬ p ^ 2 ∣ 1 + 17 ^ e := by
    intro hd
    have h1 : p ^ 2 ∣ 2 ^ (4 * u + 1) * 17 ^ e * ∏ q ∈ S, q := by
      rw [← hbal]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd _) _
    have hco : Nat.Coprime (p ^ 2) (2 ^ (4 * u + 1) * 17 ^ e) :=
      Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).mpr hp2))
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (by norm_num)).mpr hp17)))
    have h2 := hco.dvd_of_dvd_mul_left h1
    rw [← Finset.mul_prod_erase S (fun q => q) hq0S, pow_two] at h2
    have h3 := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
    obtain ⟨q, hqS, hrq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp h3
    have hrq' := (Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_of_mem_erase hqS)).1).mp hrq
    exact Finset.ne_of_mem_erase hqS hrq'.symm
  have h2W : 2 ∣ 1 + 17 ^ e := by omega
  have hco2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  obtain ⟨t, ht⟩ := hco2.mul_dvd_of_dvd_of_dvd h2W hpd
  have ht0 : t ≠ 0 := by
    rintro rfl
    omega
  have ht3 : t % 3 = 1 := by
    apply mod3one t ht0
    intro r hr hrt
    obtain ⟨t', ht'⟩ := hrt
    have hrW : r ∣ 1 + 17 ^ e := ⟨2 * p * t', by rw [ht, ht']; ring⟩
    have hr2 : r ≠ 2 := by
      rintro rfl
      have : 1 + 17 ^ e = 4 * (p * t') := by rw [ht, ht']; ring
      omega
    have hrp : r ≠ p := by
      rintro rfl
      exact hsq ⟨2 * t', by rw [ht, ht']; ring⟩
    have hr3 : r ≠ 3 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hrW
      omega
    have hr30 : r % 3 ≠ 0 := by
      intro h0
      exact hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hr32 : r % 3 ≠ 2 := fun h => hrp (hB r hr hr2 h hrW)
    omega
  have hmm : (2 * p * t) % 3 = 1 := by
    have h2p : (2 * p) % 3 = 1 := by omega
    rw [Nat.mul_mod, h2p, ht3]
  rw [← ht] at hmm
  omega

end OMA.P_Erdos1052_kernel17

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_kernel17.kernel17
