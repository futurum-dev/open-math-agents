import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3

-- Step Erdos1052.erdos_1052.R4.H1.R3.H3.R3.H1: simple primes 1 mod 3 with even v2(1 + p) inject, with multiplicity, into the odd primes 2 mod 3 via q-adic valuations

namespace OMA.P_Erdos1052_count

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


-- A unitary perfect number is even: otherwise every factor 1 + p ^ e is even, so there is one prime and 1 + p ^ e = 2 p ^ e.
theorem two_dvd (n : ℕ) (hn0 : n ≠ 0)
    (hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) : 2 ∣ n := by
  by_contra hodd
  have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    intro p hp h
    exact hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have h1 : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two (hne2 p hp)).pow
    exact ⟨k + 1, by omega⟩
  rw [Finset.prod_const, hsum] at h1
  have hk1 : n.primeFactors.card ≤ 1 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
    have h3 := h2.trans h1
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at h3
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1'
  · have h2 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h2, Finset.prod_empty] at hsum
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hpm : p ∈ n.primeFactors := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hsum hpp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpm)
    have h2 := hpr.two_le
    omega

-- A number that is 2 mod 3 has a prime factor that is 2 mod 3.
theorem ex2 : ∀ m : ℕ, m % 3 = 2 → ∃ q, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    obtain ⟨q0, hq0, hd⟩ := Nat.exists_prime_and_dvd hm1
    by_cases h2 : q0 % 3 = 2
    · exact ⟨q0, hq0, hd, h2⟩
    · obtain ⟨m', rfl⟩ := hd
      have hq3 : q0 % 3 ≠ 0 := by
        intro h0
        have h := Nat.mul_mod q0 m' 3
        rw [h0, zero_mul] at h
        omega
      have h1 : q0 % 3 = 1 := by omega
      have hm' : m' % 3 = 2 := by
        have h := Nat.mul_mod q0 m' 3
        rw [h1, one_mul, Nat.mod_mod] at h
        omega
      have hlt : m' < q0 * m' := by
        have h2le := hq0.two_le
        have hpos : 0 < m' := by omega
        nlinarith
      obtain ⟨q, hq, hqd, hq2⟩ := ih m' hlt hm'
      exact ⟨q, hq, Dvd.dvd.mul_left hqd q0, hq2⟩

-- Each simple prime p = 1 mod 3 with v2(1 + p) even gives an odd prime q = 2 mod 3 dividing 1 + p; q-adic valuations in
-- the product formula bound the number of such p per q by the exponent of q.
theorem count : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Even ((1 + p).factorization 2))).card ≤
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2), n.factorization q := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hFq : ∀ q, q ≠ 2 →
      ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization q = n.factorization q := by
    intro q hq2
    have h : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)).factorization q =
        (2 * n).factorization q := by rw [hsum]
    rw [Nat.factorization_prod (fun x _ => (Nat.add_pos_left Nat.one_pos _).ne'),
      Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hq2), zero_add] at h
    exact h
  have ex : ∀ p ∈ n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Even ((1 + p).factorization 2)),
      ∃ q, q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2) ∧ q ∣ 1 + p := by
    intro p hp
    obtain ⟨hpm, hp2, he1, hp3, hev⟩ := Finset.mem_filter.mp hp
    have hmul : 2 ^ (1 + p).factorization 2 * ((1 + p) / 2 ^ (1 + p).factorization 2) = 1 + p :=
      Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    obtain ⟨j, hj⟩ := hev
    have h4 : 2 ^ (1 + p).factorization 2 % 3 = 1 := by
      rw [hj, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    have hm3 : ((1 + p) / 2 ^ (1 + p).factorization 2) % 3 = 2 := by
      have h := Nat.mul_mod (2 ^ (1 + p).factorization 2)
        ((1 + p) / 2 ^ (1 + p).factorization 2) 3
      rw [hmul, h4, one_mul, Nat.mod_mod] at h
      omega
    obtain ⟨q, hq, hqd, hq3⟩ := ex2 _ hm3
    have hq2 : q ≠ 2 := by
      intro h
      rw [h] at hqd
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hqd
    have hqp : q ∣ 1 + p := hqd.trans (Nat.ordCompl_dvd (1 + p) 2)
    have hqp' : q ∣ 1 + p ^ n.factorization p := by
      rw [he1, pow_one]
      exact hqp
    have hq2n : q ∣ 2 * n := by
      rw [← hsum]
      exact hqp'.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hpm)
    have hqn : q ∣ n := (hq.dvd_mul.mp hq2n).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    exact ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩, hq2, hq3⟩, hqp⟩
  choose! φ hφ using ex
  calc (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Even ((1 + p).factorization 2))).card
      = ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2), ((n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Even ((1 + p).factorization 2))).filter (fun p => φ p = q)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => (hφ p hp).1)
    _ ≤ ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2), n.factorization q := Finset.sum_le_sum (fun q hq => by
        obtain ⟨hqm, hq2, -⟩ := Finset.mem_filter.mp hq
        have hqpr := Nat.prime_of_mem_primeFactors hqm
        rw [← hFq q hq2, Finset.card_eq_sum_ones]
        refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset ?_)
        · intro x hx
          obtain ⟨hxA, hxq⟩ := Finset.mem_filter.mp hx
          obtain ⟨-, -, he1, -, -⟩ := Finset.mem_filter.mp hxA
          have hd : q ∣ 1 + x ^ n.factorization x := by
            rw [he1, pow_one, ← hxq]
            exact (hφ x hxA).2
          exact (hqpr.dvd_iff_one_le_factorization (by omega)).mp hd
        · intro x hx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)

end OMA.P_Erdos1052_count

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3.H1 :=
  OMA.P_Erdos1052_count.count
