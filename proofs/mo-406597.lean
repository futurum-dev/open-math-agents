import OMAStatements.S_mo_406597
import Mathlib

lemma wit_406597 {p : ℕ} (x a b c : ℕ)
    (h : x < p ∧ a < p ∧ b < p ∧ c < p ∧ (x + p - 1) % p ≠ 0 ∧ x % p ≠ 0 ∧ (x + 1) % p ≠ 0 ∧
      a * a % p = (x + p - 1) % p ∧ b * b % p = x % p ∧ c * c % p = (x + 1) % p := by norm_num) :
    ∃ x : ℕ, x < p ∧ OMA.S_mo_406597.chi p (x + p - 1) = OMA.S_mo_406597.chi p x ∧
      OMA.S_mo_406597.chi p x = OMA.S_mo_406597.chi p (x + 1) := by
  obtain ⟨hx, ha, hb, hc, n1, n2, n3, e1, e2, e3⟩ := h
  have key : ∀ y r : ℕ, y % p ≠ 0 → r < p → r * r % p = y % p →
      OMA.S_mo_406597.chi p y = 1 := by
    intro y r h0 hr h
    unfold OMA.S_mo_406597.chi
    rw [if_neg h0, if_pos ⟨r, Finset.mem_range.2 hr, h⟩]
  refine ⟨x, hx, ?_, ?_⟩
  · rw [key _ a n1 ha e1, key _ b n2 hb e2]
  · rw [key _ b n2 hb e2, key _ c n3 hc e3]

set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_406597.main := by
  intro p hp h3 h150
  interval_cases p <;> norm_num at hp
  iterate 3
    refine iff_of_false ?_ (by norm_num)
    rintro ⟨x, hx, h⟩
    interval_cases x <;> revert h <;> decide
  all_goals refine iff_of_true ?_ (by norm_num)
  exacts [wit_406597 4 5 2 4, ⟨6, by norm_num, by decide, by decide⟩, ⟨6, by norm_num, by decide, by decide⟩, wit_406597 5 2 9 5, wit_406597 2 1 5 7, wit_406597 5 2 11 8, wit_406597 8 10 15 3, wit_406597 10 3 11 14, wit_406597 9 7 3 16, wit_406597 10 3 15 21, wit_406597 2 1 7 12, wit_406597 10 3 13 8, wit_406597 4 11 2 8, wit_406597 4 8 2 26, wit_406597 15 9 22 4, wit_406597 2 1 12 28, wit_406597 2 1 32 21, wit_406597 9 18 3 22, wit_406597 10 3 33 29, wit_406597 9 39 3 30, wit_406597 2 1 14 10, wit_406597 5 2 45 39, wit_406597 8 25 27 3, wit_406597 12 15 36 21, wit_406597 4 49 2 21, wit_406597 14 37 50 44, wit_406597 17 4 12 48, wit_406597 4 38 2 23, wit_406597 8 12 62 3, wit_406597 5 2 12 59, wit_406597 5 2 68 30]
