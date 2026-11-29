import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Primes have density at most 1/k in every interval of length n >= N(k), uniformly in the position.
Since the sum of 1/p over primes diverges, some product M of distinct primes has phi(M)/M =
prod (1 - 1/p) <= exp(-sum 1/p) <= 1/(2k). A prime in (a, a+n] either divides M (at most M + 1 values) or is
coprime to M (at most phi(M) (n/M + 1) values in the interval), so k * count <= n once n >= 4 (k+1) M. -/

namespace OMA396PD

lemma tot_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ((Nat.totient (∏ p ∈ s, p) : ℕ) : ℝ) ≤ (∏ p ∈ s, (p : ℝ)) * Real.exp (-∑ p ∈ s, (1 : ℝ) / p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hpp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hpp (hs' q hq)).mpr (fun h => hp (h ▸ hq)))
    have ih' := ih hs'
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) * Real.exp (-((1 : ℝ) / p)) := by
      rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
      have h := Real.add_one_le_exp (-((1 : ℝ) / p))
      have e : (p : ℝ) * (-((1 : ℝ) / p) + 1) = p - 1 := by
        rw [mul_add, mul_neg, mul_one_div_cancel hp0.ne']
        ring
      rw [← e]
      exact mul_le_mul_of_nonneg_left h hp0.le
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hpp, Nat.cast_mul, neg_add, Real.exp_add]
    calc ((p - 1 : ℕ) : ℝ) * ((Nat.totient (∏ q ∈ s, q) : ℕ) : ℝ)
        ≤ ((p : ℝ) * Real.exp (-((1 : ℝ) / p))) *
          ((∏ q ∈ s, (q : ℝ)) * Real.exp (-∑ q ∈ s, (1 : ℝ) / q)) :=
          mul_le_mul h1 ih' (by positivity) (by positivity)
      _ = _ := by ring

lemma exists_M (k : ℕ) : ∃ M : ℕ, 0 < M ∧ 2 * k * M.totient ≤ M := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, by simp⟩
  have hns := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n)] at hns
  obtain ⟨n, hn⟩ := (hns.eventually_ge_atTop (Real.log (2 * k))).exists
  have hsum : ∑ i ∈ Finset.range n, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
      = ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i.Prime <;> simp [Set.indicator, h]
  rw [hsum] at hn
  have ht := tot_prod ((Finset.range n).filter Nat.Prime) (fun p hp => (Finset.mem_filter.mp hp).2)
  refine ⟨∏ p ∈ (Finset.range n).filter Nat.Prime, p,
    Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos), ?_⟩
  have hk2 : (0 : ℝ) < 2 * k := by positivity
  have hexp : Real.exp (-∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / p) ≤ (2 * (k : ℝ))⁻¹ := by
    calc Real.exp (-∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / p)
        ≤ Real.exp (-Real.log (2 * k)) := Real.exp_le_exp.mpr (by linarith)
      _ = (2 * (k : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log hk2]
  have hP : (0 : ℝ) ≤ ∏ p ∈ (Finset.range n).filter Nat.Prime, (p : ℝ) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have h3 : (2 * (k : ℝ)) * ((Nat.totient (∏ p ∈ (Finset.range n).filter Nat.Prime, p) : ℕ) : ℝ)
      ≤ ((∏ p ∈ (Finset.range n).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    calc (2 * (k : ℝ)) * ((Nat.totient (∏ p ∈ (Finset.range n).filter Nat.Prime, p) : ℕ) : ℝ)
        ≤ (2 * (k : ℝ)) * ((∏ p ∈ (Finset.range n).filter Nat.Prime, (p : ℝ)) * (2 * (k : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hexp hP)) hk2.le
      _ = ∏ p ∈ (Finset.range n).filter Nat.Prime, (p : ℝ) := by
          field_simp
  exact_mod_cast h3

/-- Primes have uniformly small density in every long interval. -/
lemma dens (k : ℕ) : ∃ N : ℕ, ∀ a n : ℕ, N ≤ n →
    k * ((Finset.Ico a (a + n)).filter Nat.Prime).card ≤ n := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_M k
  refine ⟨4 * k * M + 4 * M, fun a n hn => ?_⟩
  have hsub : (Finset.Ico a (a + n)).filter Nat.Prime ⊆
      (Finset.Ico a (a + n)).filter (fun b => M.Coprime b) ∪ Finset.range (M + 1) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    by_cases hd : p ∣ M
    · exact Finset.mem_union_right _
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hM0 hd)))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hp.1, ((Nat.Prime.coprime_iff_not_dvd hp.2).mpr hd).symm⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Nat.Ico_filter_coprime_le a n hM0.ne'
  rw [Finset.card_range] at h1
  have h3 : M * (n / M) ≤ n := Nat.mul_div_le n M
  have h5 : 2 * k * M.totient * (n / M) ≤ M * (n / M) := Nat.mul_le_mul_right _ hM
  have h6 := Nat.mul_le_mul_left k (h1.trans (Nat.add_le_add_right h2 _))
  have h7 : k * 1 ≤ k * M := Nat.mul_le_mul_left k hM0
  nlinarith

end OMA396PD

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro k
  obtain ⟨N, hN⟩ := OMA396PD.dens k
  refine ⟨N, fun a n hn => ⟨(Finset.Ico (a + 1) (a + 1 + n)).filter Nat.Prime, hN (a + 1) n hn,
    fun p hp hpp => ?_⟩⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  have h1 := hp.1
  have h2 := hp.2
  exact ⟨⟨by omega, by omega⟩, hpp⟩
