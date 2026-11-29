import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R2
-- Credit: @futurum-dev

/-! Translate an extremal progression-free subset A of [1, 2^t] by 2^t. The translate S is progression-free with
|S| = r k (2^t), and every n in S has 2^t < n <= 2 * 2^t, so log_2 n >= t and each term of the sum is at least
t^3 / (2 * 2^t).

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


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2.H2 := by
  intro k t _
  classical
  obtain ⟨A, hA, hAfree, hAcard⟩ := OMA142WAvg.extremal k (2 ^ t)
  have hfree := OMA142WAvg.shift_free k 0 (2 ^ t) A (A.image (· + 2 ^ t)) hAfree
  have hfilt : (A.image (· + 2 ^ t)).filter (fun b => ∃ a ∈ A, b + 0 = a + 2 ^ t)
      = A.image (· + 2 ^ t) := by
    apply Finset.filter_true_of_mem
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a, ha, rfl⟩
  rw [hfilt] at hfree
  refine ⟨A.image (· + 2 ^ t), hfree, ?_⟩
  have hcard : (A.image (· + 2 ^ t)).card = Erdos142.r k (2 ^ t) := by
    rw [Finset.card_image_of_injective _ (add_left_injective (2 ^ t)), hAcard]
  have h2 : (0 : ℝ) < 2 * (2 : ℝ) ^ t := by positivity
  have hterm : ∀ n ∈ A.image (· + 2 ^ t),
      (t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    have ha' := Finset.mem_Icc.mp (hA ha)
    have hlog : t ≤ Nat.log 2 (a + 2 ^ t) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hle : a + 2 ^ t ≤ 2 * 2 ^ t := by omega
    have hn2 : ((a + 2 ^ t : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ t := by exact_mod_cast hle
    have hnpos : (0 : ℝ) < ((a + 2 ^ t : ℕ) : ℝ) := by
      have : 0 < a + 2 ^ t := by omega
      exact_mod_cast this
    have hl : (t : ℝ) ^ 3 ≤ ((Nat.log 2 (a + 2 ^ t) : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlog) 3
    rw [div_le_div_iff₀ h2 hnpos]
    calc (t : ℝ) ^ 3 * ((a + 2 ^ t : ℕ) : ℝ) ≤ (t : ℝ) ^ 3 * (2 * (2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left hn2 (by positivity)
      _ ≤ ((Nat.log 2 (a + 2 ^ t) : ℕ) : ℝ) ^ 3 * (2 * (2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_right hl h2.le
  have hsum := Finset.card_nsmul_le_sum (A.image (· + 2 ^ t))
    (fun n => ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ)) ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t)) hterm
  rw [nsmul_eq_mul, hcard] at hsum
  calc (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ)
      = (2 * (2 : ℝ) ^ t) * ((Erdos142.r k (2 ^ t) : ℝ) * ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum h2.le
