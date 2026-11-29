import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4
-- Credit: @futurum-dev

/-! Let n_c be the size of colour class c in [1, N]. The ordered pairs (x, y) of equal colour number
sum n_c^2 >= N^2 / q (Cauchy-Schwarz) and split into N diagonal pairs and twice the pairs x < y, which
correspond to the pairs (x, d) = (x, y - x) counted in the statement: N^2 <= q (N + 2 T), so N (N - q) <= 2 q T.
Counting T by the step d, some step d0 carries at least T / N of the pairs. -/

namespace OMA142PE

lemma prodcount (S D : Finset ℕ) (Q : ℕ → ℕ → Prop) [∀ a d, Decidable (Q a d)] :
    ((S ×ˢ D).filter (fun p => Q p.1 p.2)).card = ∑ d ∈ D, (S.filter (fun a => Q a d)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl (fun d _ => (Finset.card_filter _ _).symm)

lemma arith (N q T : ℕ) (h : N ^ 2 ≤ q * (N + 2 * T)) : N * (N - q) ≤ 2 * q * T := by
  rcases le_total N q with hle | hle
  · simp [Nat.sub_eq_zero_of_le hle]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    nlinarith

lemma upper (N : ℕ) (f : ℕ → ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).filter
      (fun p => p.1 < p.2)).card =
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card := by
  symm
  apply Finset.card_nbij' (fun p => (p.1, p.1 + p.2)) (fun p => (p.1, p.2 - p.1))
  · rintro ⟨x, d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hx1, hx2⟩, hd1, hd2⟩, hle, hf⟩ := hp
    exact ⟨⟨⟨⟨hx1, hx2⟩, by omega, hle⟩, hf⟩, by omega⟩
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨hx1, hx2⟩, hy1, hy2⟩, hf⟩, hlt⟩ := hp
    have e : x + (y - x) = y := by omega
    exact ⟨⟨⟨hx1, hx2⟩, by omega, by omega⟩, by omega, by rw [e]; exact hf⟩
  · rintro ⟨x, d⟩ _
    simp
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have : x + (y - x) = y := by omega
    simp [this]

lemma lower (N : ℕ) (f : ℕ → ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).filter
      (fun p => p.2 < p.1)).card =
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card := by
  symm
  apply Finset.card_nbij' (fun p => (p.1 + p.2, p.1)) (fun p => (p.2, p.1 - p.2))
  · rintro ⟨x, d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hx1, hx2⟩, hd1, hd2⟩, hle, hf⟩ := hp
    exact ⟨⟨⟨⟨by omega, hle⟩, hx1, hx2⟩, hf.symm⟩, by omega⟩
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨hx1, hx2⟩, hy1, hy2⟩, hf⟩, hlt⟩ := hp
    have e : y + (x - y) = x := by omega
    exact ⟨⟨⟨hy1, hy2⟩, by omega, by omega⟩, by omega, by rw [e]; exact hf.symm⟩
  · rintro ⟨x, d⟩ _
    simp
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have : y + (x - y) = x := by omega
    simp [this]

lemma diag (N : ℕ) (f : ℕ → ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).filter
      (fun p => p.1 = p.2)).card = N := by
  have h : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).filter
      (fun p => p.1 = p.2) = (Finset.Icc 1 N).image (fun x => (x, x)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, _⟩, _⟩, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨⟨hz, hz⟩, rfl⟩, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1)]
  simp

end OMA142PE

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4.H1 := by
  intro N q hN hq f hf
  classical
  have hmaps : ∀ x ∈ Finset.Icc 1 N, f x ∈ Finset.range q := fun x hx => Finset.mem_range.mpr (hf x hx)
  have hsum : ∑ c ∈ Finset.range q, ((Finset.Icc 1 N).filter (fun x => f x = c)).card = N := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps]
    simp
  have hcs : N ^ 2 ≤ q * ∑ c ∈ Finset.range q, ((Finset.Icc 1 N).filter (fun x => f x = c)).card ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range q)
      (f := fun c => ((Finset.Icc 1 N).filter (fun x => f x = c)).card)
    rwa [hsum, Finset.card_range] at h
  have hE : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).card
      = ∑ c ∈ Finset.range q, ((Finset.Icc 1 N).filter (fun x => f x = c)).card ^ 2 := by
    calc ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).card
        = ∑ x ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun y => f y = f x)).card := by
          rw [Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
      _ = ∑ c ∈ Finset.range q, ∑ x ∈ (Finset.Icc 1 N).filter (fun x => f x = c),
            ((Finset.Icc 1 N).filter (fun y => f y = f x)).card :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ c ∈ Finset.range q, ((Finset.Icc 1 N).filter (fun x => f x = c)).card ^ 2 := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          have hc : ∀ x ∈ (Finset.Icc 1 N).filter (fun x => f x = c),
              ((Finset.Icc 1 N).filter (fun y => f y = f x)).card
                = ((Finset.Icc 1 N).filter (fun y => f y = c)).card := by
            intro x hx
            rw [(Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, sq]
  have hsplit : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).card
      = (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).filter
          (fun p => p.1 = p.2)).card
        + (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).filter
          (fun p => p.1 < p.2)).card
        + (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => f p.2 = f p.1)).filter
          (fun p => p.2 < p.1)).card := by
    rw [Finset.card_filter (fun p : ℕ × ℕ => p.1 = p.2), Finset.card_filter (fun p : ℕ × ℕ => p.1 < p.2),
      Finset.card_filter (fun p : ℕ × ℕ => p.2 < p.1), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [OMA142PE.diag, OMA142PE.upper, OMA142PE.lower] at hsplit
  have hmain : N * (N - q) ≤ 2 * q * ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card := by
    apply OMA142PE.arith
    rw [← hE, hsplit] at hcs
    calc N ^ 2 ≤ _ := hcs
      _ = _ := by ring
  refine ⟨hmain, ?_⟩
  have hT := OMA142PE.prodcount (Finset.Icc 1 N) (Finset.Icc 1 N)
    (fun x d => x + d ≤ N ∧ f (x + d) = f x)
  obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 N)
    (fun d => ((Finset.Icc 1 N).filter (fun x => x + d ≤ N ∧ f (x + d) = f x)).card)
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hN⟩⟩
  refine ⟨d0, hd0, ?_⟩
  have hle : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card
      ≤ N * ((Finset.Icc 1 N).filter (fun x => x + d0 ≤ N ∧ f (x + d0) = f x)).card := by
    rw [hT]
    have := Finset.sum_le_card_nsmul (Finset.Icc 1 N)
      (fun d => ((Finset.Icc 1 N).filter (fun x => x + d ≤ N ∧ f (x + d) = f x)).card) _ hmax
    simpa using this
  have h3 : N * (N - q) ≤ N * (2 * q * ((Finset.Icc 1 N).filter
      (fun x => x + d0 ≤ N ∧ f (x + d0) = f x)).card) := by
    calc N * (N - q) ≤ _ := hmain
      _ ≤ 2 * q * (N * ((Finset.Icc 1 N).filter (fun x => x + d0 ≤ N ∧ f (x + d0) = f x)).card) :=
          Nat.mul_le_mul_left _ hle
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by omega)
