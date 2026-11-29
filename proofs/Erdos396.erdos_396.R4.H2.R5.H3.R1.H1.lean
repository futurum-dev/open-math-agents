import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R5.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R5.H3.R1
-- Credit: @futurum-dev

/-! Square sieve. If p^2 divides M (t + 1) - 1 - i with t < T then p <= sqrt (M T), and p > B does not divide M.
For fixed i and p the admissible t lie in one residue class mod p^2, so there are at most T / p^2 + 1 of them.
Summing over B < p <= sqrt (M T): the +1's give at most sqrt (M T), and N / (m+1) + N / (m+1)^2 <= N / m
(natural division) telescopes to sum_{m > B} T / m^2 <= T / B. The bad set is the union over i <= k and p. -/

namespace OMA396Sieve

lemma step (N m : ℕ) (hm : 1 ≤ m) : N / (m + 1) + N / (m + 1) ^ 2 ≤ N / m := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have ha : N / (m + 1) * (m + 1) ≤ N := Nat.div_mul_le_self _ _
  have hq : N / (m + 1) ^ 2 * (m + 1) ^ 2 ≤ N := Nat.div_mul_le_self _ _
  have hqa : N / (m + 1) ^ 2 * (m + 1) ≤ N / (m + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc N / (m + 1) ^ 2 * (m + 1) * (m + 1) = N / (m + 1) ^ 2 * (m + 1) ^ 2 := by ring
      _ ≤ N := hq
  generalize N / (m + 1) ^ 2 = q at *
  generalize N / (m + 1) = a at *
  nlinarith

lemma tail (N B : ℕ) (hB : 1 ≤ B) :
    ∀ S, B ≤ S → ∑ m ∈ Finset.Ioc B S, N / m ^ 2 + N / S ≤ N / B := by
  intro S hS
  induction S, hS using Nat.le_induction with
  | base => simp
  | succ S hS ih =>
    rw [Finset.sum_Ioc_succ_top hS]
    have := step N S (by omega)
    linarith

lemma classCount (T : Finset ℕ) (q N : ℕ) (hT : ∀ t ∈ T, t ≤ N)
    (hdiv : ∀ t ∈ T, ∀ t' ∈ T, t ≤ t' → q ∣ t' - t) : T.card ≤ N / q + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have h0 := T.min'_mem hne
  have hmin : ∀ t ∈ T, T.min' hne ≤ t := fun t ht => T.min'_le t ht
  calc T.card ≤ (Finset.range (N / q + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t - T.min' hne) / q)
        · intro t ht
          have ht' := Finset.mem_coe.mp ht
          refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
          have hle : t - T.min' hne ≤ N := by
            have := hT t ht'
            omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
        · intro t ht t' ht' h
          have ht1 := Finset.mem_coe.mp ht
          have ht1' := Finset.mem_coe.mp ht'
          have d1 := hdiv _ h0 t ht1 (hmin t ht1)
          have d2 := hdiv _ h0 t' ht1' (hmin t' ht1')
          have e1 := Nat.div_mul_cancel d1
          have e2 := Nat.div_mul_cancel d2
          have h' : (t - T.min' hne) / q = (t' - T.min' hne) / q := h
          rw [h'] at e1
          have m1 := hmin t ht1
          have m2 := hmin t' ht1'
          omega
    _ = N / q + 1 := Finset.card_range _

def Tset (M T i p : ℕ) : Finset ℕ :=
  (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)

lemma mem_Tset {M T i p t : ℕ} :
    t ∈ Tset M T i p ↔ t < T ∧ p ^ 2 ∣ M * (t + 1) - 1 - i := by
  simp [Tset]

lemma card_Tset (k B M T i p : ℕ) (hM : k + 1 < M) (hMB : ∀ q : ℕ, q.Prime → q ∣ M → q ≤ B)
    (hi : i ≤ k) (hpp : p.Prime) (hBp : B < p) : (Tset M T i p).card ≤ T / p ^ 2 + 1 := by
  refine classCount (Tset M T i p) (p ^ 2) T ?_ ?_
  · intro t ht
    exact (mem_Tset.mp ht).1.le
  · intro t ht t' ht' hle
    obtain ⟨-, hd⟩ := mem_Tset.mp ht
    obtain ⟨-, hd'⟩ := mem_Tset.mp ht'
    have g1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have e1 : M * (t' + 1) = t' * M + M := by ring
    have e2 : M * (t + 1) = t * M + M := by ring
    have e3 : (t' - t) * M = t' * M - t * M := Nat.sub_mul t' t M
    have g2 : t * M ≤ t' * M := Nat.mul_le_mul_right M hle
    have hnd : ¬ p ∣ M := fun h => by
      have := hMB p hpp h
      omega
    have hcop : Nat.Coprime (p ^ 2) M :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hnd)
    have hsub : p ^ 2 ∣ (M * (t' + 1) - 1 - i) - (M * (t + 1) - 1 - i) := Nat.dvd_sub hd' hd
    have e : (M * (t' + 1) - 1 - i) - (M * (t + 1) - 1 - i) = (t' - t) * M := by omega
    rw [e] at hsub
    exact hcop.dvd_of_dvd_mul_right hsub

end OMA396Sieve

open OMA396Sieve in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1.H1 := by
  intro k B M T hM hB2 hkB hMB
  classical
  obtain ⟨S, hSdef⟩ : ∃ S, S = Nat.sqrt (M * T) := ⟨_, rfl⟩
  rw [← hSdef]
  have hsumP : ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1) ≤ T / B + S := by
    calc ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1)
        ≤ ∑ m ∈ Finset.Ioc B S, (T / m ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ m ∈ Finset.Ioc B S, T / m ^ 2 + (S - B) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one]
      _ ≤ T / B + S := by
          have hnn1 : 0 ≤ T / B := Nat.zero_le _
          have hnn2 : 0 ≤ T / S := Nat.zero_le _
          have h5 : S - B ≤ S := Nat.sub_le S B
          rcases Nat.lt_or_ge S B with h | h
          · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
            linarith
          · have := tail T B (by omega) S h
            linarith
  refine ⟨(Finset.range (k + 1)).biUnion
    (fun i => ((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p => Tset M T i p)), ?_, ?_⟩
  · calc ((Finset.range (k + 1)).biUnion
          (fun i => ((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p => Tset M T i p))).card
        ≤ ∑ i ∈ Finset.range (k + 1),
            (((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p => Tset M T i p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1) :=
          Finset.sum_le_sum (fun i hi => Finset.card_biUnion_le.trans (Finset.sum_le_sum
            (fun p hp => card_Tset k B M T i p hM hMB (by have := Finset.mem_range.mp hi; omega)
              (Finset.mem_filter.mp hp).2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1)))
      _ ≤ ∑ i ∈ Finset.range (k + 1), (T / B + S) := Finset.sum_le_sum (fun i _ => hsumP)
      _ = (k + 1) * (T / B + S) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ (k + 1) * (T / B + S + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · intro t ht i hik p hp hBp hdvd
    have hpS : p ≤ S := by
      rw [hSdef, Nat.le_sqrt]
      have g1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
      have h3 := Nat.le_of_dvd (by omega) hdvd
      have h4 : p ^ 2 = p * p := sq p
      omega
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hpS⟩, hp⟩, mem_Tset.mpr ⟨ht, hdvd⟩⟩⟩
