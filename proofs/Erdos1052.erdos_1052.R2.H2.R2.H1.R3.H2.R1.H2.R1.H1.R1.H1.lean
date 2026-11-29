import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R1.H1.R1.H1: residues of the Aurifeuillean factors L, M by k mod 4; small k excluded

theorem OMA.aurres (k x w : ℕ) (hx : x = 2 ^ k) (hw : w = x * x) :
    (k % 4 = 0 ∧ x % 5 = 1 ∧ w % 5 = 1) ∨ (k % 4 = 3 ∧ x % 5 = 3 ∧ w % 5 = 4) ∨
    (k % 4 = 1 ∧ x % 5 = 2 ∧ w % 5 = 4 ∧ x % 3 = 2 ∧ w % 3 = 1) ∨
      (k % 4 = 2 ∧ x % 5 = 4 ∧ w % 5 = 1 ∧ x % 3 = 1 ∧ w % 3 = 1) := by
  have key5 : x % 5 = 2 ^ (k % 4) % 5 := by
    rw [hx]
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have key3 : x % 3 = 2 ^ (k % 2) % 3 := by
    rw [hx]
    conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hw5 : w % 5 = (x % 5) * (x % 5) % 5 := by rw [hw]; exact Nat.mul_mod x x 5
  have hw3 : w % 3 = (x % 3) * (x % 3) % 3 := by rw [hw]; exact Nat.mul_mod x x 3
  clear hx hw
  have h4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = k % 4 := ⟨_, rfl⟩
  rw [← hr] at key5 h4
  interval_cases r
  · norm_num at key5
    rw [key5] at hw5; norm_num at hw5
    left; omega
  · have hk2 : k % 2 = 1 := by omega
    rw [hk2] at key3
    norm_num at key5 key3
    rw [key5] at hw5; rw [key3] at hw3
    norm_num at hw5 hw3
    right; right; left; omega
  · have hk2 : k % 2 = 0 := by omega
    rw [hk2] at key3
    norm_num at key5 key3
    rw [key5] at hw5; rw [key3] at hw3
    norm_num at hw5 hw3
    right; right; right; omega
  · norm_num at key5
    rw [key5] at hw5; norm_num at hw5
    right; left; omega

theorem OMA.om5 (x w L M a b : ℕ) (hLe : L + 2 * x = 2 * w + 1) (hMe : M = 2 * w + 1 + 2 * x)
    (ha : x % 5 = a) (hb : w % 5 = b) (h5 : 5 ∣ L) :
    (2 * b + 1 + 3 * a) % 5 = 0 ∧ M % 5 = (2 * b + 1 + 2 * a) % 5 := by omega

theorem OMA.om3 (x w L M a b : ℕ) (hLe : L + 2 * x = 2 * w + 1) (hMe : M = 2 * w + 1 + 2 * x)
    (ha : x % 3 = a) (hb : w % 3 = b) :
    L % 3 = (2 * b + 1 + a) % 3 ∧ M % 3 = (2 * b + 1 + 2 * a) % 3 := by omega

theorem OMA.om8 (x w L M : ℕ) (hLe : L + 2 * x = 2 * w + 1) (hMe : M = 2 * w + 1 + 2 * x)
    (hx8 : x % 8 = 0) (hw8 : w % 8 = 0) (h5 : 5 ∣ L) : (L / 5) % 8 = 5 ∧ M % 8 = 1 := by omega

theorem OMA.omk (k p x w L : ℕ) (hLe : L + 2 * x = 2 * w + 1) (hp13 : 13 ≤ p) (hpL : p ∣ L / 5)
    (hx2 : k = 1 → x = 2 ∧ w = 4) (hx4 : k = 2 → x = 4 ∧ w = 16) (hk : 1 ≤ k)
    (hm : k % 4 = 1 ∨ k % 4 = 2) : 5 ≤ k := by
  by_contra hlt
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with h | h
  · obtain ⟨h1, h2⟩ := hx2 h
    have hq : L / 5 = 1 := by omega
    rw [hq] at hpL
    have := Nat.dvd_one.mp hpL
    omega
  · obtain ⟨h1, h2⟩ := hx4 h
    have hq : L / 5 = 5 := by omega
    rw [hq] at hpL
    have := Nat.le_of_dvd (by norm_num) hpL
    omega

theorem OMA.omsix (k : ℕ) (h5 : 5 ≤ k) (h : k % 4 = 2) : 6 ≤ k := by omega

theorem OMA.omodd (x w L : ℕ) (hLe : L + 2 * x = 2 * w + 1) : ¬ 2 ∣ L := by omega

theorem OMA.omM (x w L M P : ℕ) (hLe : L + 2 * x = 2 * w + 1) (hMe : M = 2 * w + 1 + 2 * x)
    (e3 : P = 4 * x) : M = L + P := by omega

theorem OMA.aurcore (k p x w L M : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (hp13 : 13 ≤ p)
    (hx : x = 2 ^ k) (hw : w = x * x) (hLe : L + 2 * x = 2 * w + 1) (hMe : M = 2 * w + 1 + 2 * x)
    (h5 : 5 ∣ L) (hpL : p ∣ L / 5) :
    5 ≤ k ∧ Nat.Coprime L M ∧ (L / 5) % 8 = 5 ∧ M % 8 = 1 ∧
    ((k % 4 = 1 ∧ M % 5 = 3 ∧ L % 3 = 2 ∧ M % 3 = 1) ∨
      (k % 4 = 2 ∧ 6 ≤ k ∧ M % 5 = 1 ∧ L % 3 = 1 ∧ M % 3 = 2)) := by
  have e3 : 2 ^ (k + 2) = 4 * x := by rw [hx]; ring
  have hw8 : w % 8 = (x % 8) * (x % 8) % 8 := by rw [hw]; exact Nat.mul_mod x x 8
  have hx8' : 3 ≤ k → x % 8 = 0 := by
    intro h3
    have h8 : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 h3
    rw [← hx] at h8
    exact Nat.mod_eq_zero_of_dvd h8
  have hx2 : k = 1 → x = 2 ∧ w = 4 := by
    intro h; rw [h] at hx; norm_num at hx; rw [hx] at hw; norm_num at hw; exact ⟨hx, hw⟩
  have hx4 : k = 2 → x = 4 ∧ w = 16 := by
    intro h; rw [h] at hx; norm_num at hx; rw [hx] at hw; norm_num at hw; exact ⟨hx, hw⟩
  have hres := OMA.aurres k x w hx hw
  have hcop : Nat.Coprime L M := by
    rw [OMA.omM x w L M _ hLe hMe e3]
    exact Nat.coprime_self_add_right.mpr (Nat.Coprime.pow_right _
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (OMA.omodd x w L hLe)).symm)
  have hk4 : k % 4 = 1 ∨ k % 4 = 2 := by
    rcases hres with h | h | h | h
    · exact absurd (OMA.om5 x w L M 1 1 hLe hMe h.2.1 h.2.2 h5).1 (by norm_num)
    · exact absurd (OMA.om5 x w L M 3 4 hLe hMe h.2.1 h.2.2 h5).1 (by norm_num)
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hk5 : 5 ≤ k := OMA.omk k p x w L hLe hp13 hpL hx2 hx4 hk hk4
  have hx8 : x % 8 = 0 := hx8' (le_trans (by norm_num) hk5)
  rw [hx8] at hw8
  norm_num at hw8
  obtain ⟨g1, g2⟩ := OMA.om8 x w L M hLe hMe hx8 hw8 h5
  refine ⟨hk5, hcop, g1, g2, ?_⟩
  rcases hres with h | h | h | h
  · exact absurd (OMA.om5 x w L M 1 1 hLe hMe h.2.1 h.2.2 h5).1 (by norm_num)
  · exact absurd (OMA.om5 x w L M 3 4 hLe hMe h.2.1 h.2.2 h5).1 (by norm_num)
  · exact Or.inl ⟨h.1, (OMA.om5 x w L M 2 4 hLe hMe h.2.1 h.2.2.1 h5).2,
      (OMA.om3 x w L M 2 1 hLe hMe h.2.2.2.1 h.2.2.2.2).1,
      (OMA.om3 x w L M 2 1 hLe hMe h.2.2.2.1 h.2.2.2.2).2⟩
  · exact Or.inr ⟨h.1, OMA.omsix k hk5 h.1, (OMA.om5 x w L M 4 1 hLe hMe h.2.1 h.2.2.1 h5).2,
      (OMA.om3 x w L M 1 1 hLe hMe h.2.2.2.1 h.2.2.2.2).1,
      (OMA.om3 x w L M 1 1 hLe hMe h.2.2.2.1 h.2.2.2.2).2⟩

theorem OMA.auriflm : ∀ k p : ℕ, 1 ≤ k → p.Prime → 13 ≤ p →
    let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
    let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
    5 ∣ L → p ∣ L / 5 →
    5 ≤ k ∧ Nat.Coprime L M ∧ (L / 5) % 8 = 5 ∧ M % 8 = 1 ∧
    ((k % 4 = 1 ∧ M % 5 = 3 ∧ L % 3 = 2 ∧ M % 3 = 1) ∨
      (k % 4 = 2 ∧ 6 ≤ k ∧ M % 5 = 1 ∧ L % 3 = 1 ∧ M % 3 = 2)) := by
  intro k p hk hp hp13 L M h5 hpL
  have hxw : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_self _
  have e1 : 2 ^ (2 * k + 1) = 2 * (2 ^ k * 2 ^ k) := by ring
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  refine OMA.aurcore k p (2 ^ k) (2 ^ k * 2 ^ k) L M hk hp hp13 rfl rfl ?_ ?_ h5 hpL
  · show 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1) + 2 * 2 ^ k = 2 * (2 ^ k * 2 ^ k) + 1
    rw [e1, e2]; omega
  · show 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1) = 2 * (2 ^ k * 2 ^ k) + 1 + 2 * 2 ^ k
    rw [e1, e2]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.auriflm
