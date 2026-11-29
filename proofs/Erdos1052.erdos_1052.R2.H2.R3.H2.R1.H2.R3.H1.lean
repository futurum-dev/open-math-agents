import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R3.H1: 2 ^ 3 is 1 mod 7 and 2 ^ 8 is 1 mod 17, so each product is 1 + q modulo the prime; q = 7 or 17 contradicts 32 dividing 1 + q

namespace OMA.P_Erdos1052_mod7mod17

theorem modred (q P k : ℕ) (hP : 1 < P) (hk : 2 ^ k % P = 1) :
    (2 ^ ((1 + q).factorization 2 % k) * ordCompl[2] (1 + q)) % P = (1 + q) % P := by
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  obtain ⟨c, hc⟩ : ∃ c, c = ordCompl[2] (1 + q) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = (1 + q).factorization 2 := ⟨_, rfl⟩
  rw [← hc, ← hf] at hm
  rw [← hc, ← hf]
  have hsplit : 2 ^ f = 2 ^ (f % k) * (2 ^ k) ^ (f / k) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hpow : 2 ^ f % P = 2 ^ (f % k) % P :=
    calc 2 ^ f % P = (2 ^ (f % k) * (2 ^ k) ^ (f / k)) % P := by rw [← hsplit]
      _ = (2 ^ (f % k) % P) * ((2 ^ k) ^ (f / k) % P) % P := Nat.mul_mod _ _ _
      _ = (2 ^ (f % k) % P) * 1 % P := by
          rw [Nat.pow_mod (2 ^ k) (f / k) P, hk, one_pow, Nat.mod_eq_of_lt hP]
      _ = 2 ^ (f % k) % P := by rw [mul_one, Nat.mod_mod]
  rw [← hm, Nat.mul_mod (2 ^ f), hpow, ← Nat.mul_mod]

theorem step : ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 3 →
    r % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 3) →
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 := by
  intro q hq r hr h32 hv4 hr3 hr5
  have h7' : (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 = (1 + q) % 7 :=
    modred q 7 3 (by norm_num) (by norm_num)
  have h17' : (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 = (1 + q) % 17 :=
    modred q 17 8 (by norm_num) (by norm_num)
  have hle := Nat.le_of_dvd (by omega) h32
  constructor
  · intro h
    have h1 : (1 + q) % 7 = 1 := h7'.symm.trans h
    have hd : 7 ∣ q := by omega
    have h2 := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hq).mp hd
    omega
  · intro h
    have h1 : (1 + q) % 17 = 1 := h17'.symm.trans h
    have hd : 17 ∣ q := by omega
    have h2 := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 17) hq).mp hd
    omega

end OMA.P_Erdos1052_mod7mod17

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3.H1 :=
  OMA.P_Erdos1052_mod7mod17.step
