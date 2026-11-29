import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R60.H1.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R3
-- Credit: @futurum-dev

/-! Pigeonhole on pair sums. The |A|^2 pairs of A x A have sums in [2, 2N], at most 2N values, so some sum s is
attained by at least |A|^2 / (2N) pairs. B = {a in A : a <= s, s - a in A} is symmetric under a -> s - a and the
first coordinate maps the fibre of s injectively into B. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3.H1 := by
  intro N A hA
  classical
  have hmaps : ∀ x ∈ A ×ˢ A, x.1 + x.2 ∈ Finset.Icc 2 (2 * N) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    have a1 := Finset.mem_Icc.mp (hA h1)
    have a2 := Finset.mem_Icc.mp (hA h2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ∅, Finset.empty_subset _, by simp, by simp⟩
  obtain ⟨a0, ha0⟩ := hne
  have htne : (Finset.Icc 2 (2 * N)).Nonempty :=
    ⟨a0 + a0, hmaps (a0, a0) (Finset.mem_product.mpr ⟨ha0, ha0⟩)⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.Icc 2 (2 * N))
    (fun b => ((A ×ˢ A).filter (fun x => x.1 + x.2 = b)).card) htne
  have hsum : (A ×ˢ A).card
      = ∑ b ∈ Finset.Icc 2 (2 * N), ((A ×ˢ A).filter (fun x => x.1 + x.2 = b)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle : (A ×ˢ A).card
      ≤ (Finset.Icc 2 (2 * N)).card * ((A ×ˢ A).filter (fun x => x.1 + x.2 = s)).card := by
    rw [hsum]
    have := Finset.sum_le_card_nsmul (Finset.Icc 2 (2 * N)) _ _ hmax
    simpa using this
  have htc : (Finset.Icc 2 (2 * N)).card ≤ 2 * N := by
    rw [Nat.card_Icc]; omega
  refine ⟨s, A.filter (fun a => a ≤ s ∧ s - a ∈ A), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxA, hxs, hy⟩ := Finset.mem_filter.mp hx
    refine ⟨s - x, Finset.mem_filter.mpr ⟨hy, by omega, ?_⟩, by omega⟩
    have e : s - (s - x) = x := by omega
    rw [e]; exact hxA
  · have hfib : ((A ×ˢ A).filter (fun x => x.1 + x.2 = s)).card
        ≤ (A.filter (fun a => a ≤ s ∧ s - a ∈ A)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨hxP, hxs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxP
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h1, by omega, ?_⟩)
        have e : s - x.1 = x.2 := by omega
        rw [e]; exact h2
      · intro x hx y hy hxy
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        have hxy' : x.1 = y.1 := hxy
        exact Prod.ext hxy' (by omega)
    calc A.card ^ 2 = (A ×ˢ A).card := by rw [Finset.card_product, sq]
      _ ≤ (Finset.Icc 2 (2 * N)).card * ((A ×ˢ A).filter (fun x => x.1 + x.2 = s)).card := hle
      _ ≤ 2 * N * (A.filter (fun a => a ≤ s ∧ s - a ∈ A)).card := Nat.mul_le_mul htc hfib
