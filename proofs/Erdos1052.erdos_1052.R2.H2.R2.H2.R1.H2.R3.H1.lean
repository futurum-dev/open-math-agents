import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H1: the odd parts of 1+p and 1+r divide 2^(a+1) c prod S, are odd, and are prime to every member of S.
-- Proof drafted by the futurum-dev scout agent, compiled and checked here.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro c a u S hS hbal p hp r hr hpr hno
  push_neg at hno
  have hAd : ordCompl[2] (1+p) ∣ 1+p := Nat.ordCompl_dvd (1+p) 2
  have hBd : ordCompl[2] (1+r) ∣ 1+r := Nat.ordCompl_dvd (1+r) 2
  have hprod : (1+p)*(1+r) ∣ ∏ z ∈ S, (1+z) := by
    rw [← Finset.mul_prod_erase S (fun z => 1+z) hp]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun z => 1+z) (Finset.mem_erase.mpr ⟨hpr.symm, hr⟩))
  have h1 : ordCompl[2] (1+p) * ordCompl[2] (1+r) ∣ (2*(2^a*c)) * ∏ z ∈ S, z := by
    rw [← hbal]; exact (mul_dvd_mul hAd hBd).trans (hprod.trans (dvd_mul_left _ _))
  have hodd : Nat.Coprime (ordCompl[2] (1+p) * ordCompl[2] (1+r)) 2 :=
    Nat.Coprime.mul_left (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
  have hcopP : Nat.Coprime (ordCompl[2] (1+p) * ordCompl[2] (1+r)) (∏ z ∈ S, z) := by
    apply Nat.Coprime.prod_right
    intro w hw
    rw [Nat.coprime_comm]
    refine (Nat.Prime.coprime_iff_not_dvd (hS w hw)).mpr fun hd => ?_
    rcases (Nat.Prime.dvd_mul (hS w hw)).mp hd with h | h
    · exact (hno w hw).1 (h.trans hAd)
    · exact (hno w hw).2 (h.trans hBd)
  have h2 := hcopP.dvd_of_dvd_mul_right h1
  have h3 : ordCompl[2] (1+p) * ordCompl[2] (1+r) ∣ 2^(a+1)*c := by convert h2 using 1; ring
  exact (hodd.pow_right (a+1)).dvd_of_dvd_mul_left h3
