import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3
-- Credit: @futurum-dev

/-! Translation averaging with the weights w n = (log n)^s / n on [1, N]: each n lies in exactly |E| of the 2N
translates E + N - t (t < 2N) of an extremal progression-free set E, so one translate (intersected with [1, N],
still progression-free) carries at least r k N / (2N) of the total mass. On (sqrt N, N] we have log n >= (log N)/2
and the reciprocals sum to at least (2/5) log N, so the total mass is at least (log N / 2)^s (2/5) log N; D = 5 * 2^s.

Source: lemma A.af (progression-free sets have no explicit progression) is taken from the merged proof
file proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H1.lean of this repository, by that file's author. -/

namespace A

open Erdos142 Finset

lemma af {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, tt⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have zc : T.card = k := by simp [T, card_image_of_injective _ hf]
    have zs : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact tt i (mem_range.1 hi)
    exact hk'.not_ge (hA _ zs ⟨a, d, by simp [zc], hT⟩)
  · intro hno T zs hT
    obtain ⟨a, d, zc, tt⟩ := hT
    have zm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [tt]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [tt, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using zm 0 (by omega)
      rw [hs] at zc
      exact hk'.ne (by simpa using zc)
    exact (hno ⟨a, d, hd, fun i hi => zs (zm i hi)⟩).elim

end A

namespace OMA142WAvg

open Erdos142 Finset

lemma free_iff' (k : ℕ) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · rw [_root_.A.af hk]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · omega
      · exact h
  · constructor
    · intro _; exact Or.inl hk
    · intro _ t _ _
      exact_mod_cast hk

lemma shift_free (k N t : ℕ) (S W : Finset ℕ) (hSfree : (S : Set ℕ).IsAPOfLengthFree k) :
    (((W.filter (fun b => ∃ a ∈ S, b + N = a + t) : Finset ℕ)) : Set ℕ).IsAPOfLengthFree k := by
  classical
  rw [free_iff'] at hSfree ⊢
  rcases hSfree with hk | hSfree
  · exact Or.inl hk
  right
  rintro ⟨a0, d, hd, h⟩
  have hk0 : 0 < k := by
    by_contra hk0
    exact hSfree ⟨0, 1, one_pos, fun i hi => absurd hi (by omega)⟩
  have h0 := h 0 hk0
  rw [Finset.mem_coe, Finset.mem_filter] at h0
  obtain ⟨a', ha', e0⟩ := h0.2
  refine hSfree ⟨a0 + N - t, d, hd, fun i hi => ?_⟩
  have hi' := h i hi
  rw [Finset.mem_coe, Finset.mem_filter] at hi'
  obtain ⟨a, ha, e⟩ := hi'.2
  have e1 : a0 + N - t + i * d = a := by
    simp only [zero_mul, add_zero] at e0
    omega
  rw [e1]; exact Finset.mem_coe.2 ha

lemma gavg (N : ℕ) (hN : 0 < N) (S W : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hW : ∀ m ∈ W, m ≤ N) (w : ℕ → ℝ) :
    ∃ t : ℕ, (S.card : ℝ) * (∑ n ∈ W, w n) ≤
      (2 * (N : ℝ)) * (∑ n ∈ W.filter (fun b => ∃ a ∈ S, b + N = a + t), w n) := by
  classical
  have hcount : ∀ n ∈ W,
      ((Finset.range (2 * N)).filter (fun t => ∃ a ∈ S, n + N = a + t)).card = S.card := by
    intro n hn
    have hn1 := hW n hn
    have himg : (Finset.range (2 * N)).filter (fun t => ∃ a ∈ S, n + N = a + t)
        = S.image (fun a => n + N - a) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, a, ha, e⟩
        exact ⟨a, ha, by omega⟩
      · rintro ⟨a, ha, rfl⟩
        have ha1 := Finset.mem_Icc.1 (hS ha)
        exact ⟨by omega, a, ha, by omega⟩
    rw [himg]
    apply Finset.card_image_of_injOn
    intro a1 h1 a2 h2 h
    have ha1 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 h1))
    have ha2 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 h2))
    simp only at h
    omega
  have hsum : ∑ t ∈ Finset.range (2 * N), ∑ n ∈ W.filter (fun b => ∃ a ∈ S, b + N = a + t), w n
      = (S.card : ℝ) * ∑ n ∈ W, w n := by
    calc ∑ t ∈ Finset.range (2 * N), ∑ n ∈ W.filter (fun b => ∃ a ∈ S, b + N = a + t), w n
        = ∑ t ∈ Finset.range (2 * N), ∑ n ∈ W, if (∃ a ∈ S, n + N = a + t) then w n else 0 :=
          Finset.sum_congr rfl (fun t _ => Finset.sum_filter _ _)
      _ = ∑ n ∈ W, ∑ t ∈ Finset.range (2 * N), if (∃ a ∈ S, n + N = a + t) then w n else 0 :=
          Finset.sum_comm
      _ = ∑ n ∈ W, (S.card : ℝ) * w n := by
          refine Finset.sum_congr rfl (fun n hn => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount n hn]
      _ = (S.card : ℝ) * ∑ n ∈ W, w n := by rw [Finset.mul_sum]
  have hN' : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := Finset.range (2 * N))
    (f := fun _ => (S.card : ℝ) * (∑ n ∈ W, w n) / (2 * (N : ℝ)))
    (g := fun t => ∑ n ∈ W.filter (fun b => ∃ a ∈ S, b + N = a + t), w n)
    ⟨0, Finset.mem_range.2 (by omega)⟩ (by
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
      exact le_refl _)
  refine ⟨t, ?_⟩
  rw [div_le_iff₀ hN'] at ht
  linarith

lemma extremal (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hmem : r k N ∈ {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m} := by
    apply Nat.sSup_mem
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
      rw [free_iff']
      by_cases hk0 : 0 < k
      · right
        rintro ⟨a, d, -, h⟩
        simpa using h 0 hk0
      · left; omega
    · refine ⟨N, ?_⟩
      rintro _ ⟨S, hS, -, rfl⟩
      simpa using Finset.card_le_card hS
  obtain ⟨A0, hA, hAfree, hAcard⟩ := hmem
  exact ⟨A0, hA, hAfree, hAcard⟩

end OMA142WAvg

lemma OMA142WAvg.harm (m : ℕ) : ∀ N : ℕ, m ≤ N →
    Real.log ((N : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤ ∑ a ∈ Finset.Ioc m N, ((a : ℝ))⁻¹ := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((N : ℝ) + 2) / ((N : ℝ) + 1) by positivity)
    rw [Real.log_div (by positivity) hpos.ne'] at h
    have e : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = (((N + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    have e2 : (((N + 1 : ℕ) : ℝ)) + 1 = (N : ℝ) + 2 := by push_cast; ring
    rw [e2]
    linarith

lemma OMA142WAvg.harm2 (N : ℕ) (hN1 : 1 ≤ N) (hl : 10 ≤ Real.log (N : ℝ)) :
    (2 / 5 : ℝ) * Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Ioc (Nat.sqrt N) N, ((n : ℝ))⁻¹ := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := OMA142WAvg.harm (Nat.sqrt N) N (Nat.sqrt_le_self N)
  have hs1 : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr hN1
  have hsR : (1 : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt N : ℝ)) * (Nat.sqrt N : ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le N
  have h2 : Real.log ((Nat.sqrt N : ℝ) + 1) ≤ Real.log (2 * (Nat.sqrt N : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have h3 : Real.log ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by nlinarith) hsq
  rw [Real.log_mul (by linarith) (by linarith)] at h3
  have h4 : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hNR (by linarith)
  have h5 := Real.log_two_lt_d9
  linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3.H1 := by
  intro s hs k hk
  refine ⟨5 * (2 : ℝ) ^ s, by positivity, ?_⟩
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 10, Filter.eventually_ge_atTop 1] with N hl hN1
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  obtain ⟨E, hE, hEfree, hEcard⟩ := OMA142WAvg.extremal k N
  obtain ⟨t, ht⟩ := OMA142WAvg.gavg N hN1 E (Finset.Icc 1 N) hE
    (fun m hm => (Finset.mem_Icc.1 hm).2) (fun n => Real.log (n : ℝ) ^ s / (n : ℝ))
  rw [hEcard] at ht
  refine ⟨_, Finset.filter_subset _ _, OMA142WAvg.shift_free k N t E (Finset.Icc 1 N) hEfree, ?_⟩
  have hterm : ∀ n ∈ Finset.Ioc (Nat.sqrt N) N,
      (Real.log (N : ℝ) / 2) ^ s * ((n : ℝ))⁻¹ ≤ Real.log (n : ℝ) ^ s / (n : ℝ) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsq : N < n * n := lt_of_lt_of_le (Nat.lt_succ_sqrt N) (Nat.mul_le_mul hn'.1 hn'.1)
    have hlogn : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((n : ℝ) * n) :=
        Real.log_le_log hNR (by exact_mod_cast hsq.le)
      rw [Real.log_mul hnpos.ne' hnpos.ne'] at h1
      linarith
    have h2 : (Real.log (N : ℝ) / 2) ^ s ≤ Real.log (n : ℝ) ^ s :=
      Real.rpow_le_rpow (by linarith) hlogn hs.le
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hnpos.le)
  have hsub : Finset.Ioc (Nat.sqrt N) N ⊆ Finset.Icc 1 N := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, hn'.2⟩
  have hX0 : 0 ≤ (Real.log (N : ℝ) / 2) ^ s := Real.rpow_nonneg (by linarith) s
  have hsum : (Real.log (N : ℝ) / 2) ^ s * ((2 / 5 : ℝ) * Real.log (N : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ s / (n : ℝ) := by
    calc (Real.log (N : ℝ) / 2) ^ s * ((2 / 5 : ℝ) * Real.log (N : ℝ))
        ≤ (Real.log (N : ℝ) / 2) ^ s * ∑ n ∈ Finset.Ioc (Nat.sqrt N) N, ((n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (OMA142WAvg.harm2 N hN1 hl) hX0
      _ = ∑ n ∈ Finset.Ioc (Nat.sqrt N) N, (Real.log (N : ℝ) / 2) ^ s * ((n : ℝ))⁻¹ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ Finset.Ioc (Nat.sqrt N) N, Real.log (n : ℝ) ^ s / (n : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ s / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ =>
            div_nonneg (Real.rpow_nonneg (Real.log_nonneg
              (by exact_mod_cast (Finset.mem_Icc.mp hn).1)) s) (Nat.cast_nonneg n))
  have e1 : Real.log (N : ℝ) ^ (1 + s) = Real.log (N : ℝ) * Real.log (N : ℝ) ^ s := by
    rw [Real.rpow_add hL0, Real.rpow_one]
  have e2 : (Real.log (N : ℝ) / 2) ^ s * (2 : ℝ) ^ s = Real.log (N : ℝ) ^ s := by
    rw [← Real.mul_rpow (by linarith) (by norm_num)]
    congr 1
    ring
  have hr : (0 : ℝ) ≤ ((Erdos142.r k N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ 5 / 2 * (2 : ℝ) ^ s := by positivity
  have h6 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsum hr).trans ht) hP
  rw [e1, ← e2]
  nlinarith [h6]
