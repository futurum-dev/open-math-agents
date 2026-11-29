import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H1: primes dividing 2 ^ a + 1 are not 7 mod 8, so twice the sum of v2(1 + p ^ e) is at most a + 3

namespace OMA.P_Erdos1052_dyadic

theorem v2_lt (m k : ℕ) (hm : m ≠ 0) (h : ¬ 2 ^ k ∣ m) : m.factorization 2 < k := by
  by_contra hc
  exact h ((Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr (by omega))

-- For a prime p > 3 dividing 2^a + 1: the order of 2 has 2-adic valuation v2(a) + 1; -1 is a square for even a and -2 is a square for odd a.
theorem main_part : ∀ p a : ℕ, p.Prime → 3 < p → 1 ≤ a → p ∣ 2 ^ a + 1 →
    (orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1 ∧
    p % 8 ≠ 7 ∧ (1 + p).factorization 2 ≤ 2 ∧
    (Even a → p % 4 = 1 ∧ (1 + p).factorization 2 = 1) ∧
    (4 ∣ a → p % 8 = 1) ∧
    (Odd a → (p % 8 = 1 ∨ p % 8 = 3)) := by
  intro p a hp hp3 ha hd
  haveI : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h : (2 : ZMod p) ^ a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      exact h2
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2')
    omega
  have hone : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, h]
    norm_num
  have hdvd : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_of_pow_eq_one hone
  have h2a0 : 2 * a ≠ 0 := by omega
  have ho0 : orderOf (2 : ZMod p) ≠ 0 := fun h0 => h2a0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  have hnd : ¬ orderOf (2 : ZMod p) ∣ a := by
    intro hda
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hda
    rw [h] at h1
    have h3 : (2 : ZMod p) = 0 := by
      have h4 : (1 : ZMod p) + 1 = 0 := by
        nth_rewrite 1 [← h1]
        norm_num
      rw [← h4]
      norm_num
    exact h2ne h3
  have key : ∀ q, (orderOf (2 : ZMod p)).factorization q ≤
      (if 2 = q then 1 else 0) + a.factorization q := by
    intro q
    have hle := (Nat.factorization_le_iff_dvd ho0 h2a0).mpr hdvd q
    rw [Nat.factorization_mul two_ne_zero ha0, Finsupp.add_apply, Nat.prime_two.factorization,
      Finsupp.single_apply] at hle
    exact hle
  have hv : (orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1 := by
    have k2 := key 2
    rw [if_pos rfl] at k2
    by_contra hne
    apply hnd
    rw [← Nat.factorization_le_iff_dvd ho0 ha0]
    intro q
    by_cases hq : 2 = q
    · subst hq
      omega
    · have kq := key q
      rw [if_neg hq, zero_add] at kq
      exact kq
  have hsub : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hp1 : 1 + p ≠ 0 := by omega
  have hev : Even a → p % 4 = 1 := by
    rintro ⟨k, hk⟩
    have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by rw [← pow_add, ← hk, h]⟩
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  have hod : Odd a → (p % 8 = 1 ∨ p % 8 = 3) := by
    rintro ⟨k, hk⟩
    have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨2 ^ (k + 1), ?_⟩
      rw [← pow_add]
      have e : k + 1 + (k + 1) = a + 1 := by omega
      rw [e, pow_succ, h]
      norm_num
    exact (ZMod.exists_sq_eq_neg_two_iff (by omega)).mp hsq
  have h7 : p % 8 ≠ 7 := by
    rcases Nat.even_or_odd a with he | ho
    · have := hev he
      omega
    · have := hod ho
      omega
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  refine ⟨hv, h7, ?_, ?_, ?_, hod⟩
  · have := v2_lt (1 + p) 3 hp1 (by rw [e8]; omega)
    omega
  · intro he
    have h4 := hev he
    refine ⟨h4, ?_⟩
    have hlt := v2_lt (1 + p) 2 hp1 (by rw [e4]; omega)
    have hge := (Nat.prime_two.dvd_iff_one_le_factorization hp1).mp (by omega)
    omega
  · intro h4a
    rw [← e4] at h4a
    have hfa := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp h4a
    have h8 : 2 ^ 3 ∣ orderOf (2 : ZMod p) :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ho0).mpr (by omega)
    have h8' := h8.trans hsub
    rw [e8] at h8'
    omega

theorem threepow (e : ℕ) : 3 ^ e % 8 = 1 ∨ 3 ^ e % 8 = 3 := by
  induction e with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

-- For odd p that is not 7 mod 8: v2(1 + p ^ e) ≤ 2, and it is 1 when p is 1 mod 4.
theorem vle (p e : ℕ) (hodd : p % 2 = 1) (h7 : p % 8 ≠ 7) :
    (1 + p ^ e).factorization 2 ≤ 2 ∧ (p % 4 = 1 → (1 + p ^ e).factorization 2 ≤ 1) := by
  have hne : 1 + p ^ e ≠ 0 := by omega
  have h1 : p % 4 = 1 → (1 + p ^ e).factorization 2 ≤ 1 := by
    intro h4
    have e1 := Nat.pow_mod p e 4
    rw [h4, one_pow] at e1
    have hlt := v2_lt (1 + p ^ e) 2 hne (by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega)
    omega
  refine ⟨?_, h1⟩
  by_cases h4 : p % 4 = 1
  · have hle := h1 h4
    omega
  · have h8 : p % 8 = 3 := by omega
    have e1 := Nat.pow_mod p e 8
    rw [h8] at e1
    have h3 := threepow e
    have hlt := v2_lt (1 + p ^ e) 3 hne (by
      rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
      omega)
    omega

theorem fin (σ a c : ℕ) (h : 4 ^ σ * 4 ^ c ≤ 8 * 2 ^ a) : 2 * (σ + c) ≤ a + 3 := by
  have h1 : (2 : ℕ) ^ (2 * (σ + c)) = 4 ^ σ * 4 ^ c := by
    rw [pow_mul, ← pow_add]
    norm_num
  have h2 : (2 : ℕ) ^ (a + 3) = 8 * 2 ^ a := by
    rw [pow_add, mul_comm]
    norm_num
  rw [← h1, ← h2] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

-- Primes dividing 2 ^ a + 1 are not 7 mod 8, so 4 ^ v2(1 + p ^ e) ≤ p except for p = 3, 11 (where it is at most 16);
-- the product of the primes is at most 2 ^ a + 1.
theorem dyadic : ∀ (a : ℕ) (S : Finset ℕ) (e : ℕ → ℕ), 0 < a →
    (∀ p ∈ S, p.Prime ∧ p ∣ 2 ^ a + 1) →
    2 * (∑ p ∈ S, (1 + p ^ e p).factorization 2) ≤ a + 3 := by
  intro a S e ha hS
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    have hd := (hS p hp).2
    by_contra h
    have h2 : 2 ∣ p := by omega
    have h3 := h2.trans hd
    have h4 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have h7 : ∀ p ∈ S, p % 8 ≠ 7 := by
    intro p hp
    by_cases h3 : 3 < p
    · exact (main_part p a (hS p hp).1 h3 ha (hS p hp).2).2.1
    · omega
  have hv := fun p hp => vle p (e p) (hodd p hp) (h7 p hp)
  have key : ∀ p ∈ S, p ≠ 3 → p ≠ 11 → 4 ^ (1 + p ^ e p).factorization 2 ≤ p := by
    intro p hpS h3 h11
    obtain ⟨hv2, hv1⟩ := hv p hpS
    have h2le := (hS p hpS).1.two_le
    have ho := hodd p hpS
    have h7' := h7 p hpS
    by_cases h4 : p % 4 = 1
    · have hle := hv1 h4
      calc 4 ^ (1 + p ^ e p).factorization 2 ≤ 4 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
        _ = 4 := by norm_num
        _ ≤ p := by omega
    · calc 4 ^ (1 + p ^ e p).factorization 2 ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hv2
        _ = 16 := by norm_num
        _ ≤ p := by omega
  have hprod : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ S ∧ p ≠ 3 ∧ p ≠ 11) →
      4 ^ (∑ p ∈ T, (1 + p ^ e p).factorization 2) ≤ ∏ p ∈ T, p := by
    intro T hT
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun p _ => Nat.zero_le _)
      (fun p hp => key p (hT p hp).1 (hT p hp).2.1 (hT p hp).2.2)
  have hdvd : ∏ p ∈ S, p ∣ 2 ^ a + 1 :=
    Finset.prod_primes_dvd (2 ^ a + 1) (fun p hp => (hS p hp).1.prime) (fun p hp => (hS p hp).2)
  have hle : ∏ p ∈ S, p ≤ 2 ^ a + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  have hV : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have peel : ∀ (T : Finset ℕ) (q : ℕ), q ∈ T → (1 + q ^ e q).factorization 2 ≤ 2 →
      ∑ p ∈ T, (1 + p ^ e p).factorization 2 ≤ 2 + ∑ p ∈ T.erase q, (1 + p ^ e p).factorization 2 ∧
      q * ∏ p ∈ T.erase q, p = ∏ p ∈ T, p := by
    intro T q hq hq2
    have h1 : (1 + q ^ e q).factorization 2 + ∑ p ∈ T.erase q, (1 + p ^ e p).factorization 2 = ∑ p ∈ T, (1 + p ^ e p).factorization 2 :=
      Finset.add_sum_erase T (fun p => (1 + p ^ e p).factorization 2) hq
    exact ⟨by omega, Finset.mul_prod_erase T (fun p => p) hq⟩
  have h44 : (4 : ℕ) ^ 4 = 256 := by norm_num
  have h42 : (4 : ℕ) ^ 2 = 16 := by norm_num
  have h40 : (4 : ℕ) ^ 0 = 1 := by norm_num
  by_cases h3 : 3 ∈ S
  · obtain ⟨a1, b1⟩ := peel S 3 h3 (hv 3 h3).1
    by_cases h11 : 11 ∈ S.erase 3
    · obtain ⟨a2, b2⟩ := peel (S.erase 3) 11 h11 (hv 11 (Finset.mem_of_mem_erase h11)).1
      have hp := hprod ((S.erase 3).erase 11) (fun p hp =>
        ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp),
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1, (Finset.mem_erase.mp hp).1⟩)
      rw [← b1, ← b2] at hle
      have hU : 1 ≤ 4 ^ (∑ p ∈ (S.erase 3).erase 11, (1 + p ^ e p).factorization 2) := Nat.one_le_pow _ _ (by norm_num)
      have hf := fin (∑ p ∈ (S.erase 3).erase 11, (1 + p ^ e p).factorization 2) a 4 (by
        rw [h44]
        omega)
      omega
    · have hp := hprod (S.erase 3) (fun p hp =>
        ⟨Finset.mem_of_mem_erase hp, (Finset.mem_erase.mp hp).1,
          fun h => h11 (by rw [← h]; exact hp)⟩)
      rw [← b1] at hle
      have hf := fin (∑ p ∈ S.erase 3, (1 + p ^ e p).factorization 2) a 2 (by
        rw [h42]
        omega)
      omega
  · by_cases h11 : 11 ∈ S
    · obtain ⟨a2, b2⟩ := peel S 11 h11 (hv 11 h11).1
      have hp := hprod (S.erase 11) (fun p hp =>
        ⟨Finset.mem_of_mem_erase hp, fun h => h3 (by rw [← h]; exact Finset.mem_of_mem_erase hp),
          (Finset.mem_erase.mp hp).1⟩)
      rw [← b2] at hle
      have hf := fin (∑ p ∈ S.erase 11, (1 + p ^ e p).factorization 2) a 2 (by
        rw [h42]
        omega)
      omega
    · have hp := hprod S (fun p hp =>
        ⟨hp, fun h => h3 (by rw [← h]; exact hp), fun h => h11 (by rw [← h]; exact hp)⟩)
      have hf := fin (∑ p ∈ S, (1 + p ^ e p).factorization 2) a 0 (by
        rw [h40]
        omega)
      omega

end OMA.P_Erdos1052_dyadic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.H1 :=
  OMA.P_Erdos1052_dyadic.dyadic
