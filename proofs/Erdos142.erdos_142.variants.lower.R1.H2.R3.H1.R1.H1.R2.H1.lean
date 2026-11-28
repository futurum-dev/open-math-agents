import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2
-- Credit: @futurum-dev

/-! Turan bound for the independence number, by strong induction on the number of vertices:
remove a vertex v of minimum degree together with its neighbours, apply the induction hypothesis to
the rest, and add v back. The removed set R (size s) accounts for at least s(s-1) ordered adjacent
pairs, hence at least s(s-1)/2 edges, and the numerical step is the Cauchy-Schwarz inequality
(a+s)^2 <= (x+s^2)(b+1) whenever a^2 <= x b. -/

namespace OMATuran

open Finset

lemma arith (a s x b D : ℕ) (h1 : a ^ 2 ≤ x * b) (h2 : x + s ^ 2 ≤ D) :
    (a + s) ^ 2 ≤ D * (b + 1) := by
  have key : 2 * a * s ≤ x + s ^ 2 * b := by
    by_contra hc
    push Not at hc
    have e1 : (x + s ^ 2 * b) ^ 2 < (2 * a * s) ^ 2 := Nat.pow_lt_pow_left hc (by norm_num)
    have e2 : (2 * a * s) ^ 2 = 4 * s ^ 2 * (a ^ 2) := by ring
    have e3 : 4 * s ^ 2 * (a ^ 2) ≤ 4 * s ^ 2 * (x * b) := Nat.mul_le_mul_left _ h1
    have e4 : 4 * x * (s ^ 2 * b) ≤ (x + s ^ 2 * b) ^ 2 := four_mul_le_sq_add x (s ^ 2 * b)
    have e5 : 4 * s ^ 2 * (x * b) = 4 * x * (s ^ 2 * b) := by ring
    linarith
  calc (a + s) ^ 2 = a ^ 2 + 2 * a * s + s ^ 2 := by ring
    _ ≤ x * b + (x + s ^ 2 * b) + s ^ 2 := by linarith
    _ = (x + s ^ 2) * (b + 1) := by ring
    _ ≤ D * (b + 1) := Nat.mul_le_mul_right _ h2

theorem turan : ∀ (n : ℕ) (V : Type) (A : Finset V) (E : Finset (V × V)), A.card = n →
    (∀ e ∈ E, e.1 ≠ e.2) →
    ∃ B ⊆ A, A.card ^ 2 ≤ (A.card + 2 * E.card) * B.card ∧
      ∀ e ∈ E, e.1 ∈ B → e.2 ∉ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V A E hn hE
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  let N : V → Finset V := fun v => A.filter (fun u => u ≠ v ∧ ((v, u) ∈ E ∨ (u, v) ∈ E))
  have hNmem : ∀ v u, u ∈ N v ↔ u ∈ A ∧ u ≠ v ∧ ((v, u) ∈ E ∨ (u, v) ∈ E) := by
    intro v u
    simp [N]
  obtain ⟨v, hvA, hvmin⟩ := Finset.exists_min_image A (fun v => (N v).card) hne
  have hvN : v ∉ N v := by
    intro h
    exact ((hNmem v v).mp h).2.1 rfl
  have hRA : insert v (N v) ⊆ A := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hvA
    · exact ((hNmem v u).mp hu).1
  have hRcard : (insert v (N v)).card = (N v).card + 1 := Finset.card_insert_of_notMem hvN
  have hA'card : (A \ insert v (N v)).card + (insert v (N v)).card = A.card :=
    Finset.card_sdiff_add_card_eq_card hRA
  have hE'sub : E.filter (fun e => e.1 ∈ A \ insert v (N v) ∧ e.2 ∈ A \ insert v (N v)) ⊆ E :=
    Finset.filter_subset _ _
  have hlt : (A \ insert v (N v)).card < n := by omega
  obtain ⟨B', hB'A', hB'card, hB'ind⟩ := ih (A \ insert v (N v)).card hlt V (A \ insert v (N v))
    (E.filter (fun e => e.1 ∈ A \ insert v (N v) ∧ e.2 ∈ A \ insert v (N v))) rfl
    (fun e he => hE e (hE'sub he))
  -- edge counting
  have hcount : (insert v (N v)).card * (N v).card +
      2 * (E.filter (fun e => e.1 ∈ A \ insert v (N v) ∧ e.2 ∈ A \ insert v (N v))).card
      ≤ 2 * E.card := by
    set R := insert v (N v) with hR
    set E' := E.filter (fun e => e.1 ∈ A \ R ∧ e.2 ∈ A \ R) with hE'
    have h1 : R.card * (N v).card ≤ ∑ u ∈ R, (N u).card := by
      have := Finset.card_nsmul_le_sum R (fun u => (N u).card) (N v).card
        (fun u hu => hvmin u (hRA hu))
      simpa [smul_eq_mul] using this
    have h2 : ∑ u ∈ R, (N u).card = (R.sigma N).card := (Finset.card_sigma R N).symm
    have h3 : ((R.sigma N).image (fun x : Sigma (fun _ : V => V) => (x.1, x.2))).card
        = (R.sigma N).card := by
      apply Finset.card_image_of_injective
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have h4 : (R.sigma N).image (fun x : Sigma (fun _ : V => V) => (x.1, x.2))
        ⊆ (E \ E') ∪ (E \ E').image Prod.swap := by
      intro p hp
      obtain ⟨⟨u, w⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨huR, hwN⟩ := Finset.mem_sigma.mp hx
      have huA' : u ∉ A \ R := fun h => (Finset.mem_sdiff.mp h).2 huR
      obtain ⟨-, -, hor⟩ := (hNmem u w).mp hwN
      rcases hor with h | h
      · apply Finset.mem_union_left
        refine Finset.mem_sdiff.mpr ⟨h, fun hc => ?_⟩
        exact huA' (Finset.mem_filter.mp hc).2.1
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(w, u), Finset.mem_sdiff.mpr ⟨h, fun hc => ?_⟩, rfl⟩
        exact huA' (Finset.mem_filter.mp hc).2.2
    have h5 : ((E \ E') ∪ (E \ E').image Prod.swap).card ≤ (E \ E').card + (E \ E').card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h6 : (E \ E').card + E'.card = E.card := Finset.card_sdiff_add_card_eq_card hE'sub
    have h7 := Finset.card_le_card h4
    omega
  have hvB' : v ∉ B' := fun h =>
    (Finset.mem_sdiff.mp (hB'A' h)).2 (Finset.mem_insert_self v (N v))
  refine ⟨insert v B', ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hvA
    · exact (Finset.mem_sdiff.mp (hB'A' hu)).1
  · rw [Finset.card_insert_of_notMem hvB', ← hA'card]
    apply arith _ _ _ _ _ hB'card
    have hsq : (insert v (N v)).card ^ 2
        = (insert v (N v)).card * (N v).card + (insert v (N v)).card := by
      rw [hRcard]; ring
    omega
  · intro e he h1 h2
    have hee : e = (e.1, e.2) := rfl
    rcases Finset.mem_insert.mp h1 with h1 | h1 <;> rcases Finset.mem_insert.mp h2 with h2 | h2
    · exact hE e he (h1.trans h2.symm)
    · have h2' := Finset.mem_sdiff.mp (hB'A' h2)
      apply h2'.2
      apply Finset.mem_insert_of_mem
      refine (hNmem v e.2).mpr ⟨h2'.1, fun h => hE e he (h1.trans h.symm), Or.inl ?_⟩
      rw [← h1]; exact he
    · have h1' := Finset.mem_sdiff.mp (hB'A' h1)
      apply h1'.2
      apply Finset.mem_insert_of_mem
      refine (hNmem v e.1).mpr ⟨h1'.1, fun h => hE e he (h.trans h2.symm), Or.inr ?_⟩
      rw [← h2]; exact he
    · exact hB'ind e (Finset.mem_filter.mpr ⟨he, hB'A' h1, hB'A' h2⟩) h1 h2

end OMATuran

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H1 :=
  fun V A E hE => OMATuran.turan A.card V A E rfl hE
