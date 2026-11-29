import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R6.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R6.H2.R2.H2.R2
-- Credit: @futurum-dev

/-! Take a prime 2N < p <= 4N (Bertrand) and T = the image of S in ZMod p, of the same size since N < p. A pair
(a, d) with d = 0 gives a progression in T iff a is in T. A pair with d != 0 would, by rectification (the lifts
x_i satisfy x_(i+1) = x_i + D or x_(i+1) + p = x_i + D with D = val d, and 1 <= x_i <= N, p > 2N force the same
alternative at every index), give an integer progression of positive step in S, which is progression-free. So the
pairs are exactly the (a, 0) with a in T.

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



namespace OMA142Rect

lemma rect_seq (x : ℕ → ℕ) (k N M D : ℕ) (_hk : 2 ≤ k) (hM : 2 * N ≤ M) (hD : 0 < D) (hDM : D < M)
    (hx : ∀ i < k, 1 ≤ x i ∧ x i ≤ N)
    (hstep : ∀ i, i + 1 < k → x (i + 1) = x i + D ∨ x (i + 1) + M = x i + D) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, ∃ j < k, b + i * e = x j := by
  rcases Nat.lt_or_ge D N with hdN | hdN
  · refine ⟨x 0, D, hD, ?_⟩
    have key : ∀ i, i < k → x i = x 0 + i * D := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h0 := ih (by omega)
        have h1 := hx i (by omega)
        have h2 := hx (i + 1) hi
        rw [Nat.succ_mul]
        rcases hstep i hi with e | e
        · omega
        · exfalso; omega
    intro i hi
    exact ⟨i, hi, (key i hi).symm⟩
  · refine ⟨x (k - 1), M - D, by omega, ?_⟩
    have key : ∀ j, j < k → x (k - 1 - j) = x (k - 1) + j * (M - D) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h0 := ih (by omega)
        have h1 := hx (k - 1 - (j + 1)) (by omega)
        have h2 := hx (k - 1 - j) (by omega)
        have e := hstep (k - 1 - (j + 1)) (by omega)
        have e3 : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
        rw [e3] at e
        rw [Nat.succ_mul]
        rcases e with e | e
        · exfalso; omega
        · omega
    intro i hi
    exact ⟨k - 1 - i, by omega, (key i hi).symm⟩


lemma lift (k N p : ℕ) (hk : 2 ≤ k) (hpN : 2 * N < p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hex : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ S.image (fun n : ℕ => (n : ZMod p))) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  classical
  have : NeZero p := ⟨by omega⟩
  obtain ⟨a, d, hd, hmem⟩ := hex
  let x : ℕ → ℕ := fun i => if hi : i < k then (Finset.mem_image.mp (hmem i hi)).choose else 0
  have hx_spec (i : ℕ) (hi : i < k) : x i ∈ S ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    simpa only [x, dif_pos hi] using (Finset.mem_image.mp (hmem i hi)).choose_spec
  have hx : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hx_spec i hi).1)
  have hD : 0 < d.val := (ZMod.val_pos).2 hd
  have hDp : d.val < p := ZMod.val_lt d
  have hstep : ∀ i, i + 1 < k → x (i + 1) = x i + d.val ∨ x (i + 1) + p = x i + d.val := by
    intro i hi
    have h0 := (hx_spec i (by omega)).2
    have h1 := (hx_spec (i + 1) hi).2
    have hc : ((x (i + 1) : ℕ) : ZMod p) = ((x i + d.val : ℕ) : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, h1, h0]
      push_cast
      ring
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hc
    have b1 := hx (i + 1) hi
    have b0 := hx i (by omega)
    rw [Nat.mod_eq_of_lt (by omega : x (i + 1) < p)] at hm
    rcases Nat.lt_or_ge (x i + d.val) p with h2 | h2
    · left; rw [hm]; exact Nat.mod_eq_of_lt h2
    · right
      rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hm
      omega
  obtain ⟨b, e, he, hbe⟩ := rect_seq x k N p d.val (by omega) (by omega) hD hDp hx hstep
  refine ⟨b, e, he, fun i hi => ?_⟩
  obtain ⟨j, hj, hje⟩ := hbe i hi
  rw [hje]; exact (hx_spec j hj).1

end OMA142Rect

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2.H2 := by
  intro k N S hk hN hS hfree
  classical
  obtain ⟨p, hp, hlow, hhigh⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI := Fact.mk hp
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.mp (hS (Finset.mem_coe.mp hx))
    have hy' := Finset.mem_Icc.mp (hS (Finset.mem_coe.mp hy))
    have h := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rcases (OMA142WAvg.free_iff' k (S : Set ℕ)).1 hfree with h | h
    · omega
    · simpa using h
  have key : ∀ z : ZMod p × ZMod p,
      (∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ S.image (fun n : ℕ => (n : ZMod p))) ↔
        z ∈ (S.image (fun n : ℕ => (n : ZMod p))).image (fun a => (a, (0 : ZMod p))) := by
    intro z
    rw [Finset.mem_image]
    constructor
    · intro h
      by_cases hz : z.2 = 0
      · refine ⟨z.1, ?_, Prod.ext rfl hz.symm⟩
        have h0 := h 0 (Finset.mem_range.mpr (by omega))
        simpa using h0
      · exfalso
        apply hno
        exact OMA142Rect.lift k N p (by omega) hlow S hS
          ⟨z.1, z.2, hz, fun i hi => h i (Finset.mem_range.mpr hi)⟩
    · rintro ⟨a, ha, rfl⟩ i _
      simpa using ha
  refine ⟨p, ⟨hp⟩, hlow, by omega, S.image (fun n : ℕ => (n : ZMod p)),
    Finset.card_image_of_injOn hinj, ?_⟩
  trans ((S.image (fun n : ℕ => (n : ZMod p))).image (fun a => (a, (0 : ZMod p)))).card
  · congr 1
    ext z
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact key z
  · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1),
      Finset.card_image_of_injOn hinj]
