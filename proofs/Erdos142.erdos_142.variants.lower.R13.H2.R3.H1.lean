import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R13.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R13.H2.R3
-- Credit: @futurum-dev

/-! Gluing along a sparse subsequence. Put g 0 = 0, g (i+1) = 2 b (g i) + 1, so the exponent ranges
[b (g i), 2 b (g i)) are pairwise disjoint, and let A be the union of the S (g i). Call (4 * 4^j, 5 * 4^j] the
shell j. Three consecutive terms x < y < z of a progression in A lie in one shell: z < 2 y rules out a higher
shell for z, and then x = 2 y - z > 3 * 4^j rules out a lower shell for x. So a whole k-term progression (k >= 3)
lies in one shell, hence inside a single S (g i), which is progression-free.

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

namespace OMA142Glue

def Sh (x j : ℕ) : Prop := 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j

lemma pow4 {i j : ℕ} (h : i < j) : 4 * 4 ^ i ≤ 4 ^ j := by
  calc 4 * 4 ^ i = 4 ^ (i + 1) := by ring
    _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h

lemma sh_le {x y i j : ℕ} (hx : Sh x i) (hy : Sh y j) (hxy : x ≤ y) : i ≤ j := by
  by_contra h
  have h0 := pow4 (Nat.lt_of_not_le h)
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  omega

lemma sh_unique {x i j : ℕ} (hx : Sh x i) (hx' : Sh x j) : i = j :=
  le_antisymm (sh_le hx hx' le_rfl) (sh_le hx' hx le_rfl)

lemma shell3 {x y z jx jy jz : ℕ} (hx : Sh x jx) (hy : Sh y jy) (hz : Sh z jz) (hxy : x < y)
    (hmid : x + z = 2 * y) : jy = jx ∧ jz = jx := by
  have h1 : jy ≤ jz := sh_le hy hz (by omega)
  have h2 : jz ≤ jy := by
    by_contra h
    have h0 := pow4 (Nat.lt_of_not_le h)
    obtain ⟨a1, a2⟩ := hy
    obtain ⟨c1, c2⟩ := hz
    omega
  have e : jz = jy := le_antisymm h2 h1
  rw [e] at hz
  have h3 : jx ≤ jy := sh_le hx hy hxy.le
  have h4 : jy ≤ jx := by
    by_contra h
    have h0 := pow4 (Nat.lt_of_not_le h)
    obtain ⟨a1, a2⟩ := hy
    obtain ⟨c1, c2⟩ := hz
    obtain ⟨b1, b2⟩ := hx
    omega
  have e2 : jx = jy := le_antisymm h3 h4
  exact ⟨e2.symm, e.trans e2.symm⟩

end OMA142Glue

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3.H1 := by
  intro k hk b S hb hshell hfree
  classical
  let g : ℕ → ℕ := fun i => Nat.rec 0 (fun _ p => 2 * b p + 1) i
  have hg : ∀ i, g (i + 1) = 2 * b (g i) + 1 := fun i => rfl
  have hsep : ∀ i i', i < i' → 2 * b (g i) < b (g i') := by
    intro i i' h
    have h' : i + 1 ≤ i' := h
    induction i', h' using Nat.le_induction with
    | base =>
      have h1 := hb (g (i + 1))
      have h2 := hg i
      omega
    | succ m hm ih =>
      have h1 := hb (g (m + 1))
      have h2 := hg m
      have h3 := ih (by omega)
      omega
  have hgi : ∀ i, i ≤ g i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 := hb (g n)
      have h2 := hg n
      omega
  refine ⟨{x | ∃ i, x ∈ S (g i)}, ?_, ?_⟩
  · rw [_root_.A.af (by omega : 1 < k)]
    rintro ⟨a, d, hd, h⟩
    obtain ⟨m0, hm0⟩ := h 0 (by omega)
    obtain ⟨j0, hj0, hs0⟩ := hshell (g m0) _ hm0
    have hSh : ∀ i < k, ∃ m, a + i * d ∈ S (g m) ∧
        ∃ j ∈ Finset.Ico (b (g m)) (2 * b (g m)), OMA142Glue.Sh (a + i * d) j := by
      intro i hi
      obtain ⟨m, hm⟩ := h i hi
      exact ⟨m, hm, hshell (g m) _ hm⟩
    have hall : ∀ i, i < k → OMA142Glue.Sh (a + i * d) j0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        rcases i with _ | _ | n
        · exact hs0
        · obtain ⟨_, _, j1, _, s1⟩ := hSh 1 (by omega)
          obtain ⟨_, _, j2, _, s2⟩ := hSh 2 (by omega)
          have h3 := OMA142Glue.shell3 (x := a + 0 * d) hs0 s1 s2 (by omega) (by ring)
          rw [h3.1] at s1
          exact s1
        · obtain ⟨_, _, jn, _, sn⟩ := hSh n (by omega)
          obtain ⟨_, _, jn1, _, sn1⟩ := hSh (n + 1) (by omega)
          obtain ⟨_, _, jn2, _, sn2⟩ := hSh (n + 2) (by omega)
          have hlt : a + n * d < a + (n + 1) * d := by
            have : (n + 1) * d = n * d + d := by ring
            omega
          have h3 := OMA142Glue.shell3 sn sn1 sn2 hlt (by ring)
          have e := OMA142Glue.sh_unique sn (ih n (by omega) (by omega))
          rw [h3.2, e] at sn2
          exact sn2
    have hin : ∀ i < k, a + i * d ∈ S (g m0) := by
      intro i hi
      obtain ⟨m, hm, j, hj, sj⟩ := hSh i hi
      have e := OMA142Glue.sh_unique sj (hall i hi)
      rw [e] at hj
      have hj' := Finset.mem_Ico.mp hj
      have hj0' := Finset.mem_Ico.mp hj0
      have hmm : m = m0 := by
        rcases Nat.lt_trichotomy m m0 with hlt | heq | hgt
        · have := hsep m m0 hlt
          omega
        · exact heq
        · have := hsep m0 m hgt
          omega
      rw [hmm] at hm
      exact hm
    exact (_root_.A.af (by omega : 1 < k)).mp (hfree (g m0))
      ⟨a, d, hd, fun i hi => Finset.mem_coe.mpr (hin i hi)⟩
  · rw [Filter.frequently_atTop]
    intro n
    exact ⟨g n, hgi n, fun x hx => ⟨n, Finset.mem_coe.mp hx⟩⟩
