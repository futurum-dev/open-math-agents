import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R4
-- Credit: @futurum-dev

/-! Double counting in ZMod p. For any A' the sum over h of #{x in A' : x + h in A} is |A'| |A|. With A' = A and the
term h = 0 removed, the p - 1 nonzero differences carry |A| (|A| - 1) pairs, so some d1 != 0 has
|A| (|A| - 1) <= p |A_d1|. With A' = A_d1 the sum in the second bound equals |A_d1| |A|, and
(|A| (|A| - 1))^2 <= p |A_d1| * |A|^2. -/

namespace OMA142Pair

lemma cnt (p : ℕ) [Fact p.Prime] (A' A : Finset (ZMod p)) :
    ∑ h : ZMod p, (A'.filter (fun x => x + h ∈ A)).card = A'.card * A.card := by
  calc ∑ h : ZMod p, (A'.filter (fun x => x + h ∈ A)).card
      = ∑ h : ZMod p, ∑ x ∈ A', (if x + h ∈ A then 1 else 0) := by
        simp_rw [Finset.card_filter]
    _ = ∑ x ∈ A', ∑ h : ZMod p, (if x + h ∈ A then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ A', A.card := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.card_filter]
        exact Finset.card_bij (fun d _ => x + d) (fun d hd => (Finset.mem_filter.mp hd).2)
          (fun a _ b _ h => add_left_cancel h)
          (fun y hy => ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
            by ring⟩)
    _ = A'.card * A.card := by rw [Finset.sum_const, smul_eq_mul]

end OMA142Pair

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4.H1 := by
  intro p inst hp5 A hA
  have hs0 : ∑ d ∈ (Finset.univ.erase (0 : ZMod p)), (A.filter (fun x => x + d ∈ A)).card
      = A.card * (A.card - 1) := by
    have h1 := OMA142Pair.cnt p A A
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at h1
    have h0 : (A.filter (fun x => x + (0 : ZMod p) ∈ A)).card = A.card := by
      congr 1
      apply Finset.filter_true_of_mem
      intro x hx
      simpa using hx
    rw [h0] at h1
    have e := Nat.mul_sub_one A.card A.card
    have e2 := Nat.le_mul_self A.card
    omega
  have hne : (Finset.univ.erase (0 : ZMod p)).Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  obtain ⟨d₁, hd₁, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.univ.erase (0 : ZMod p))
    (f := fun _ => A.card * (A.card - 1))
    (g := fun d => p * (A.filter (fun x => x + d ∈ A)).card) hne (by
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hs0, hcard]
      exact Nat.mul_le_mul_right _ (Nat.sub_le p 1))
  refine ⟨d₁, (Finset.mem_erase.mp hd₁).1, hle, ?_⟩
  have h2 : ∑ h : ZMod p, (A.filter (fun x => x + d₁ ∈ A ∧ x + h ∈ A)).card
      = (A.filter (fun x => x + d₁ ∈ A)).card * A.card := by
    rw [← OMA142Pair.cnt p (A.filter (fun x => x + d₁ ∈ A)) A]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.filter_filter]
  rw [h2]
  have hb : A.card - 1 ≤ A.card := Nat.sub_le _ _
  calc (A.card * (A.card - 1)) ^ 2 = (A.card * (A.card - 1)) * (A.card * (A.card - 1)) := sq _
    _ ≤ (p * (A.filter (fun x => x + d₁ ∈ A)).card) * (A.card * A.card) :=
        Nat.mul_le_mul hle (Nat.mul_le_mul_left _ hb)
    _ = p * A.card * ((A.filter (fun x => x + d₁ ∈ A)).card * A.card) := by ring
