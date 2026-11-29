import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H1.R2.H2.R1
-- Credit: @futurum-dev

/-! Lift E to S = {val x + 1 : x in E}, a subset of [1, p] of the same size. A progression a + i d
(i < k, d > 0) inside S has d < p (two terms in [1, p]), so it reduces mod p to a progression in E with
nonzero difference. Hence S is progression-free and |E| = |S| <= r k p.

Source: the lemmas A.af, A.em, A.cr below are taken from the merged proof file
proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H1.lean of this repository, by that file's author. -/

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

lemma em {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, empty_subset _, (af hk).2 ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cr {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

end A

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R1.H1 := by
  classical
  intro k p hk hp E hE
  haveI : NeZero p := ⟨by omega⟩
  have hinj : Function.Injective (fun x : ZMod p => x.val + 1) := by
    intro x y hxy
    exact ZMod.val_injective p (by simpa using hxy)
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card :=
    Finset.card_image_of_injective _ hinj
  rw [← hcard]
  apply A.cr
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    have := ZMod.val_lt x
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · rw [A.af (by omega : 1 < k)]
    rintro ⟨a, d, hd, hall⟩
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    obtain ⟨x0, -, e0⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h0)
    obtain ⟨x1, -, e1⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h1)
    have l0 := ZMod.val_lt x0
    have l1 := ZMod.val_lt x1
    simp only [zero_mul, add_zero, one_mul] at e0 e1
    have hdp : d < p := by omega
    have hd0 : (d : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff d p).1 h
      have := Nat.le_of_dvd hd hdvd
      omega
    refine hE ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd0, fun i hi => ?_⟩
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hall i hi))
    have hval : x.val = a - 1 + i * d := by
      omega
    have hx' : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
      calc ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p)
          = ((a - 1 + i * d : ℕ) : ZMod p) := by push_cast; ring
        _ = (x.val : ZMod p) := by rw [hval]
        _ = x := ZMod.natCast_zmod_val x
    rw [hx']
    exact hx
