import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R7.H1.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R7.H1.R3
-- Credit: @futurum-dev

/-! Blocks. With m = N / b + 1 we have N <= m b <= 2 N. An extremal progression-free subset A of [1, m b] is
covered by the m translates B_j + j b of the progression-free sets B_j = {x in [1, b] : x + j b in A}, so
r k N <= r k (m b) <= m r k b, and multiplying by b gives r k N * b <= (m b) r k b <= 2 N r k b.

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



lemma OMA142Del.le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  show S.card ≤ sSup {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  · exact ⟨S, hS, hf, rfl⟩

lemma OMA142Blk.r_mul (k m N : ℕ) : Erdos142.r k (m * N) ≤ m * Erdos142.r k N := by
  classical
  obtain ⟨A, hA, hAfree, hAcard⟩ := OMA142WAvg.extremal k (m * N)
  rw [← hAcard]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hE : A = ∅ := by
      apply Finset.subset_empty.mp
      intro a ha
      have := Finset.mem_Icc.mp (hA ha)
      exfalso; omega
    simp [hE]
  let B : ℕ → Finset ℕ := fun j => (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + j * N = a + 0)
  have hB : ∀ j, (B j).card ≤ Erdos142.r k N := fun j =>
    OMA142Del.le_r k N (B j) (Finset.filter_subset _ _)
      (OMA142WAvg.shift_free k (j * N) 0 A (Finset.Icc 1 N) hAfree)
  have hcover : A ⊆ (Finset.range m).biUnion (fun j => (B j).image (fun b => b + j * N)) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp (hA ha)
    have hdm := Nat.div_add_mod (a - 1) N
    have hmod := Nat.mod_lt (a - 1) hN
    have e0 : (a - 1) / N * N = N * ((a - 1) / N) := Nat.mul_comm _ _
    have e : (a - 1) % N + 1 + (a - 1) / N * N = a := by omega
    rw [Finset.mem_biUnion]
    refine ⟨(a - 1) / N, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).mpr (by omega)),
      Finset.mem_image.mpr ⟨(a - 1) % N + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, a, ha, by omega⟩, e⟩⟩
  calc A.card ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range m, ((B j).image (fun b => b + j * N)).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range m, Erdos142.r k N :=
        Finset.sum_le_sum (fun j _ => Finset.card_image_le.trans (hB j))
    _ = m * Erdos142.r k N := by simp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3.H1 := by
  intro k b N _ hb hbN
  obtain ⟨A, hA, hAfree, hAcard⟩ := OMA142WAvg.extremal k N
  have hdm := Nat.div_add_mod N b
  have hmod := Nat.mod_lt N hb
  have e0 : (N / b + 1) * b = b * (N / b) + b := by ring
  have hNm : N ≤ (N / b + 1) * b := by omega
  have h1 : Erdos142.r k N ≤ Erdos142.r k ((N / b + 1) * b) := by
    rw [← hAcard]
    exact OMA142Del.le_r k _ A (hA.trans (Finset.Icc_subset_Icc le_rfl hNm)) hAfree
  have h2 := OMA142Blk.r_mul k (N / b + 1) b
  have h3 : (N / b + 1) * b ≤ 2 * N := by omega
  calc Erdos142.r k N * b ≤ ((N / b + 1) * Erdos142.r k b) * b :=
        Nat.mul_le_mul_right _ (h1.trans h2)
    _ = ((N / b + 1) * b) * Erdos142.r k b := by ring
    _ ≤ 2 * N * Erdos142.r k b := Nat.mul_le_mul_right _ h3
