import OMAReductions.R_Erdos396_erdos_396_R4_H2_R6
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R6.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R6
-- Credit: @futurum-dev

/-! Kummer (Nat.factorization_choose'). With n = p q + i and 2 i < p: n mod p^(j+1) = i + p (q mod p^j), so
position j + 1 is a carry of n + n iff position j is a carry of q + q, and position 1 is never a carry. The shift
j -> j + 1 is a bijection between the carry positions. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R6.H1 := by
  intro p q i hp hi
  have hp0 : 0 < p := hp.pos
  have hip : i < p := by omega
  have h1 : (p * q + i) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have h2 : (p * q + i) / p = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hip, zero_add]
  have key : ∀ j : ℕ, p ^ (j + 1) ≤ (p * q + i) % p ^ (j + 1) + (p * q + i) % p ^ (j + 1) ↔
      p ^ j ≤ q % p ^ j + q % p ^ j := by
    intro j
    rw [pow_succ', Nat.mod_mul, h1, h2]
    constructor
    · intro h
      by_contra hc
      have h3 : q % p ^ j + q % p ^ j + 1 ≤ p ^ j := by omega
      have h4 := Nat.mul_le_mul_left p h3
      nlinarith
    · intro h
      have h4 := Nat.mul_le_mul_left p h
      nlinarith
  have kn := Nat.factorization_choose' (p := p) (n := p * q + i) (k := p * q + i)
    (b := max (Nat.log p (p * q + i + (p * q + i))) (Nat.log p (q + q)) + 1 + 1) hp (by omega)
  have kq := Nat.factorization_choose' (p := p) (n := q) (k := q)
    (b := max (Nat.log p (p * q + i + (p * q + i))) (Nat.log p (q + q)) + 1) hp (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul,
    kn, kq]
  symm
  apply Finset.card_bij (fun j _ => j + 1)
  · intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    have hj3 := Finset.mem_Ico.mp hj1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (key j).mpr hj2⟩
  · intro a _ b _ h
    omega
  · intro j' hj'
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj'
    have hj3 := Finset.mem_Ico.mp hj1
    obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
    have hq := (key j).mp hj2
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp [Nat.mod_one] at hq
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hq⟩, rfl⟩
