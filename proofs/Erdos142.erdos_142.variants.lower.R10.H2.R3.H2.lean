import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R10.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R10.H2.R3
-- Credit: @futurum-dev

/-! Greedy covering by translates of a largest progression-free set A in [1, N] (|A| = r k N >= 1).
One step: for U in [1, N] some shift covers at least |U| |A| / (2N) points of U (double counting), so after
q = floor(2 N log N / |A|) + 1 steps fewer than N exp(-log N) = 1 points are uncovered, and
q |A| <= 2 N log N + N <= 4 N log N. Colour x by a shift covering it: a monochromatic progression would be a
translate of a progression inside A.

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
theorem greedy_step_aux : ∀ (N : ℕ) (S U : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N →
    U ⊆ Finset.Icc 1 N →
    ∃ t : ℕ, ((U.filter fun x => x + N ∉ S.image (fun b => t + b)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N)) := by
  classical
  intro N S U hN hS hU
  have hfib : ∀ x ∈ U, ((Finset.range (2 * N)).filter
      (fun t => x + N ∈ S.image (fun b => t + b))).card = S.card := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hU hx)
    have he : (Finset.range (2 * N)).filter (fun t => x + N ∈ S.image (fun b => t + b))
        = S.image (fun b => x + N - b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨_, b, hb, h⟩
        exact ⟨b, hb, by omega⟩
      · rintro ⟨b, hb, h⟩
        have hb' := Finset.mem_Icc.mp (hS hb)
        exact ⟨by omega, b, hb, by omega⟩
    rw [he, Finset.card_image_of_injOn]
    intro b hb b' hb' h
    have h1 := Finset.mem_Icc.mp (hS hb)
    have h2 := Finset.mem_Icc.mp (hS hb')
    simp only at h
    omega
  have key : ∑ t ∈ Finset.range (2 * N),
      (U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card = U.card * S.card := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.range (2 * N)) (t := U) (fun t x => x + N ∈ S.image (fun b => t + b))
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
    rw [e, Finset.sum_congr rfl hfib]
    simp
  have hNR : (0 : ℝ) < 2 * N := by positivity
  have hcancel : (2 * (N : ℝ)) * ((U.card : ℝ) * S.card / (2 * N)) = U.card * S.card := by
    field_simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := Finset.range (2 * N))
    (f := fun _ => (U.card : ℝ) * S.card / (2 * N))
    (g := fun t => ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ))
    (Finset.nonempty_range_iff.mpr (by omega)) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum, key]
      push_cast
      rw [hcancel])
  refine ⟨t, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun x => x + N ∈ S.image (fun b => t + b))
  have hsplitR : ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ)
      + ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) = U.card := by
    exact_mod_cast hsplit
  have hring : (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N))
      = U.card - (U.card : ℝ) * S.card / (2 * N) := by ring
  rw [hring]
  show ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) ≤ _
  linarith

theorem iterate_seq_aux (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 N → ∃ s : ℕ → ℕ,
      ((U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * N)) ^ q := by
  classical
  have hδ : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    have h1 : (A.card : ℝ) ≤ N := by exact_mod_cast (by omega : A.card ≤ N)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  intro q
  induction q with
  | zero =>
    intro U hU
    exact ⟨fun _ => 0, by simp⟩
  | succ q ih =>
    intro U hU
    obtain ⟨s, hR⟩ := ih U hU
    obtain ⟨t, ht⟩ := greedy_step_aux N A
      (U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))) hN hA
      ((Finset.filter_subset _ _).trans hU)
    refine ⟨Function.update s q t, ?_⟩
    have hsub : U.filter (fun x => ∀ i < q + 1,
          x + N ∉ A.image (fun b => Function.update s q t i + b))
        ⊆ (U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1, fun i hi => ?_⟩, ?_⟩
      · have h := hx.2 i (by omega)
        rwa [Function.update_of_ne (by omega)] at h
      · have h := hx.2 q (by omega)
        rwa [Function.update_self] at h
    have h1 : ((U.filter (fun x => ∀ i < q + 1,
          x + N ∉ A.image (fun b => Function.update s q t i + b))).card : ℝ)
        ≤ (((U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans h1 (le_trans ht (le_trans (mul_le_mul_of_nonneg_right hR hδ) (le_of_eq ?_)))
    rw [pow_succ]
    ring

namespace OMA142Col

/-- Colouring of [1, N] by q <= 4 N log N / r k N translates of a largest progression-free set,
without monochromatic k-term progressions. -/
lemma core (k N : ℕ) (hk : 1 < k) (hN1 : 1 ≤ N) (hl : 1 ≤ Real.log (N : ℝ)) :
    ∃ (q : ℕ) (c : ℕ → Fin q), (q : ℝ) * ((Erdos142.r k N : ℕ) : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ Finset.Icc 1 N) →
        ¬ ∀ i < k, c (a + i * d) = c a := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨A0, hA, hfree, hcard⟩ := OMA142WAvg.extremal k N
  have hfree' := (_root_.A.af (by omega : 1 < k)).mp hfree
  have h1 : 1 ≤ A0.card := by
    rw [hcard]
    have h := OMA142Del.le_r k N {1}
      (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_refl _, hN1⟩)) (by
        rw [_root_.A.af (by omega : 1 < k)]
        rintro ⟨a, d, hd, h⟩
        have h0 := h 0 (by omega)
        have h1 := h 1 (by omega)
        simp at h0 h1
        omega)
    simpa using h
  have hApos : (0 : ℝ) < A0.card := by exact_mod_cast h1
  have hAle : (A0.card : ℝ) ≤ N := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    exact_mod_cast (by omega : A0.card ≤ N)
  have hx0 : 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / A0.card := by positivity
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 2 * (N : ℝ) * Real.log (N : ℝ) / A0.card < (q : ℝ) ∧
      (q : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / A0.card + 1 :=
    ⟨⌊2 * (N : ℝ) * Real.log (N : ℝ) / A0.card⌋₊ + 1, by push_cast; exact Nat.lt_floor_add_one _,
      by push_cast; linarith [Nat.floor_le hx0]⟩
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_le_of_lt hx0 hq1
    exact_mod_cast this
  obtain ⟨s, hR⟩ := iterate_seq_aux N A0 hN1 hA q (Finset.Icc 1 N) (subset_refl _)
  have hIcc : ((Finset.Icc 1 N).card : ℝ) = N := by
    rw [Nat.card_Icc]
    simp
  rw [hIcc] at hR
  have hδle : 1 - (A0.card : ℝ) / (2 * N) ≤ Real.exp (-((A0.card : ℝ) / (2 * N))) := by
    have := Real.add_one_le_exp (-((A0.card : ℝ) / (2 * N)))
    linarith
  have hδ0 : 0 ≤ 1 - (A0.card : ℝ) / (2 * N) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hqδ : Real.log (N : ℝ) < (q : ℝ) * ((A0.card : ℝ) / (2 * N)) := by
    have e : (q : ℝ) * ((A0.card : ℝ) / (2 * N)) = (q : ℝ) * A0.card / (2 * N) := by ring
    rw [e, lt_div_iff₀ (by linarith)]
    rw [div_lt_iff₀ hApos] at hq1
    linarith
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ A0.image (fun b => s i + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ i < q, x + N ∉ A0.image (fun b => s i + b))).card : ℝ)
        ≤ N * (1 - (A0.card : ℝ) / (2 * N)) ^ q := hR
      _ ≤ N * Real.exp (-((A0.card : ℝ) / (2 * N))) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle _) hNR.le
      _ = N * Real.exp ((q : ℝ) * (-((A0.card : ℝ) / (2 * N)))) := by rw [Real.exp_nat_mul]
      _ < N * Real.exp (-Real.log (N : ℝ)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hNR
      _ = 1 := by
          rw [Real.exp_neg, Real.exp_log hNR]
          field_simp
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ A0.image (fun b => s i + b))) = ∅ := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i < q, x + N ∉ A0.image (fun b => s i + b))).card < 1 := by
      exact_mod_cast hsmall
    exact Finset.card_eq_zero.mp (by omega)
  have hcov : ∀ x ∈ Finset.Icc 1 N, ∃ i, i < q ∧ x + N ∈ A0.image (fun b => s i + b) := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hmem : x ∈ (Finset.Icc 1 N).filter
        (fun x => ∀ i < q, x + N ∉ A0.image (fun b => s i + b)) :=
      Finset.mem_filter.mpr ⟨hx, hcon⟩
    rw [hzero] at hmem
    simp at hmem
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin q, ∀ x ∈ Finset.Icc 1 N,
      x + N ∈ A0.image (fun b => s (c x).val + b) :=
    ⟨fun x => if h : ∃ i, i < q ∧ x + N ∈ A0.image (fun b => s i + b)
        then ⟨h.choose, h.choose_spec.1⟩ else ⟨0, hq0⟩,
      fun x hx => by
        have h := hcov x hx
        simp only [dif_pos h]
        exact h.choose_spec.2⟩
  refine ⟨q, c, ?_, ?_⟩
  · have hr : ((Erdos142.r k N : ℕ) : ℝ) = (A0.card : ℝ) := by rw [hcard]
    rw [hr]
    have h2 := mul_le_mul_of_nonneg_right hq2 hApos.le
    have e : (2 * (N : ℝ) * Real.log (N : ℝ) / A0.card + 1) * A0.card
        = 2 * (N : ℝ) * Real.log (N : ℝ) + A0.card := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl hNR.le]
  · intro a d hd hmem hmono
    have h0 := hc _ (hmem 0 (by omega))
    rw [hmono 0 (by omega)] at h0
    obtain ⟨b0, hb0, e0⟩ := Finset.mem_image.mp h0
    have e0' : s (c a).val + b0 = a + 0 * d + N := e0
    apply hfree'
    refine ⟨a + N - s (c a).val, d, hd, fun i hi => ?_⟩
    have hi' := hc _ (hmem i hi)
    rw [hmono i hi] at hi'
    obtain ⟨b, hb, e⟩ := Finset.mem_image.mp hi'
    have e' : s (c a).val + b = a + i * d + N := e
    have hb2 : a + N - s (c a).val + i * d = b := by omega
    rw [hb2]
    exact Finset.mem_coe.mpr hb

/-- The class form: every colour class inside [1, N] is progression-free. -/
lemma cls (k N q : ℕ) (hk : 1 < k) (c : ℕ → Fin q)
    (hc : ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ Finset.Icc 1 N) →
        ¬ ∀ i < k, c (a + i * d) = c a) (i : Fin q) :
    {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i}.IsAPOfLengthFree k := by
  rw [_root_.A.af hk]
  rintro ⟨a, d, hd, h⟩
  have h0 := (h 0 (by omega)).2
  simp only [zero_mul, add_zero] at h0
  exact hc a d hd (fun j hj => Finset.mem_Icc.mpr (h j hj).1)
    (fun j hj => by rw [(h j hj).2, h0])

lemma ev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ 1 ≤ Real.log (N : ℝ) := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with N h1 h2
  exact ⟨h2, h1⟩

end OMA142Col

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3.H2 := by
  intro k hk
  filter_upwards [OMA142Col.ev] with N hN
  obtain ⟨q, c, hq, hc⟩ := OMA142Col.core k N (by omega) hN.1 hN.2
  refine ⟨q, c, by rw [mul_comm]; exact hq, fun a d ha hd hle => ?_⟩
  by_contra hcon
  refine hc a d hd (fun i hi => Finset.mem_Icc.mpr ⟨by omega, ?_⟩)
    (fun i hi => by_contra (fun hne => hcon ⟨i, hi, hne⟩))
  have := Nat.mul_le_mul_right d (by omega : i ≤ k - 1)
  omega
