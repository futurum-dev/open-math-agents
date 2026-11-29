import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R2
-- Credit: @futurum-dev

/-! Local LYM double count of the pairs R ⊆ M with |R| = r and M a progression-free m-subset of [1, N]. Every
r-subset of such an M is progression-free, so there are F_m * C(m, r) pairs; each progression-free R lies in at most
C(N - r, m - r) sets M (M -> M \ R is injective into the (m - r)-subsets of [1, N] \ R). With
C(N, m) C(m, r) = C(N, r) C(N - r, m - r) this gives C(N, r) F_m <= C(N, m) F_r. -/

namespace OMA142LYM

lemma free_mono {A B : Set ℕ} {l : ℕ∞} (h : A ⊆ B) (hB : B.IsAPOfLengthFree l) :
    A.IsAPOfLengthFree l :=
  fun t ht => hB t (ht.trans h)

lemma supersets_card (U R : Finset ℕ) (m : ℕ) (hR : R ⊆ U) (hm : R.card ≤ m) :
    ((U.powersetCard m).filter (fun M => R ⊆ M)).card ≤ (U.card - R.card).choose (m - R.card) := by
  classical
  have h : ((U.powersetCard m).filter (fun M => R ⊆ M)).card
      ≤ ((U \ R).powersetCard (m - R.card)).card := by
    apply Finset.card_le_card_of_injOn (fun M => M \ R)
    · intro M hM
      obtain ⟨hM1, hRM⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hM)
      obtain ⟨hMU, hMc⟩ := Finset.mem_powersetCard.mp hM1
      refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff hMU (Finset.Subset.refl R), ?_⟩)
      have := Finset.card_sdiff_add_card_eq_card hRM
      show (M \ R).card = m - R.card
      omega
    · intro M hM M' hM' h
      have hRM := (Finset.mem_filter.mp (Finset.mem_coe.mp hM)).2
      have hRM' := (Finset.mem_filter.mp (Finset.mem_coe.mp hM')).2
      have h' : M \ R = M' \ R := h
      rw [← Finset.sdiff_union_of_subset hRM, ← Finset.sdiff_union_of_subset hRM', h']
  rw [Finset.card_powersetCard] at h
  have := Finset.card_sdiff_add_card_eq_card hR
  have e : (U \ R).card = U.card - R.card := by omega
  rwa [e] at h

lemma lym (k N r m : ℕ) (hrm : r ≤ m) (hmN : m ≤ N) (A Bm : Finset (Finset ℕ))
    (hA : ∀ S, S ∈ A ↔ S ⊆ Finset.Icc 1 N ∧ S.card = r ∧ (S : Set ℕ).IsAPOfLengthFree k)
    (hB : ∀ S, S ∈ Bm ↔ S ⊆ Finset.Icc 1 N ∧ S.card = m ∧ (S : Set ℕ).IsAPOfLengthFree k) :
    N.choose r * Bm.card ≤ N.choose m * A.card := by
  classical
  have hR : ∀ M ∈ Bm, (A.filter (fun R => R ⊆ M)).card = m.choose r := by
    intro M hM
    obtain ⟨hMU, hMc, hMf⟩ := (hB M).mp hM
    have e : A.filter (fun R => R ⊆ M) = M.powersetCard r := by
      ext R
      rw [Finset.mem_filter, hA, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hc, _⟩, hsub⟩
        exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        exact ⟨⟨hsub.trans hMU, hc, free_mono (Finset.coe_subset.mpr hsub) hMf⟩, hsub⟩
    rw [e, Finset.card_powersetCard, hMc]
  have hL : ∀ R ∈ A, (Bm.filter (fun M => R ⊆ M)).card ≤ (N - r).choose (m - r) := by
    intro R hR'
    obtain ⟨hRU, hRc, _⟩ := (hA R).mp hR'
    have h1 : (Bm.filter (fun M => R ⊆ M)).card
        ≤ (((Finset.Icc 1 N).powersetCard m).filter (fun M => R ⊆ M)).card := by
      apply Finset.card_le_card
      intro M hM
      obtain ⟨hM1, hM2⟩ := Finset.mem_filter.mp hM
      obtain ⟨hMU, hMc, _⟩ := (hB M).mp hM1
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hMU, hMc⟩, hM2⟩
    have h2 := supersets_card (Finset.Icc 1 N) R m hRU (by omega)
    rw [Nat.card_Icc, hRc, Nat.add_sub_cancel] at h2
    exact h1.trans h2
  have e1 : ∑ R ∈ A, (Bm.filter (fun M => R ⊆ M)).card
      = ∑ M ∈ Bm, (A.filter (fun R => R ⊆ M)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have e2 : Bm.card * m.choose r ≤ A.card * (N - r).choose (m - r) := by
    calc Bm.card * m.choose r = ∑ M ∈ Bm, (A.filter (fun R => R ⊆ M)).card := by
          rw [Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul]
      _ = ∑ R ∈ A, (Bm.filter (fun M => R ⊆ M)).card := e1.symm
      _ ≤ ∑ R ∈ A, (N - r).choose (m - r) := Finset.sum_le_sum hL
      _ = A.card * (N - r).choose (m - r) := by rw [Finset.sum_const, smul_eq_mul]
  have e3 : N.choose m * m.choose r = N.choose r * (N - r).choose (m - r) :=
    Nat.choose_mul (n := N) (k := m) (s := r) hrm
  have hpos : 0 < m.choose r := Nat.choose_pos hrm
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc N.choose r * Bm.card * m.choose r = N.choose r * (Bm.card * m.choose r) := by ring
    _ ≤ N.choose r * (A.card * (N - r).choose (m - r)) := Nat.mul_le_mul_left _ e2
    _ = (N.choose r * (N - r).choose (m - r)) * A.card := by ring
    _ = N.choose m * A.card * m.choose r := by rw [← e3]; ring

end OMA142LYM

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H1 := by
  intro k N r m hrm hmN
  classical
  refine OMA142LYM.lym k N r m hrm hmN _ _ ?_ ?_
  · intro S
    exact Finset.mem_filter.trans (by rw [Finset.mem_powersetCard, and_assoc])
  · intro S
    exact Finset.mem_filter.trans (by rw [Finset.mem_powersetCard, and_assoc])
