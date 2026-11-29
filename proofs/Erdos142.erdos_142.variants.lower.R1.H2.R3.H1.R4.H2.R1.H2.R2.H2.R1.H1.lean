import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H2.R2.H2.R1
-- Credit: @futurum-dev

/-! Double counting. The square of the number of x in T with x <= t < x + M is the number of pairs (x, y) with
max x y <= t < min x y + M; summing over t in [1, K + M] and exchanging the sums, each pair contributes the size of
the interval [max x y, min x y + M), which lies inside [1, K + M]. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro K M T hT hM
  classical
  have hinner : ∀ x ∈ T, ∀ y ∈ T, ∑ t ∈ Finset.Icc 1 (K + M),
      (if (x ≤ t ∧ t < x + M) then 1 else 0) * (if (y ≤ t ∧ t < y + M) then 1 else 0)
        = min x y + M - max x y := by
    intro x hx y hy
    have hx' := Finset.mem_Icc.mp (hT hx)
    have hy' := Finset.mem_Icc.mp (hT hy)
    have hpt : ∀ t, (if (x ≤ t ∧ t < x + M) then 1 else 0) * (if (y ≤ t ∧ t < y + M) then 1 else 0)
        = if (max x y ≤ t ∧ t < min x y + M) then 1 else 0 := by
      intro t
      split_ifs <;> first | rfl | omega
    have hset : (Finset.Icc 1 (K + M)).filter (fun t => max x y ≤ t ∧ t < min x y + M)
        = Finset.Ico (max x y) (min x y + M) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [Finset.sum_congr rfl (fun t _ => hpt t), Finset.sum_boole, Nat.cast_id, hset, Nat.card_Ico]
  calc _ = ∑ t ∈ Finset.Icc 1 (K + M), ∑ x ∈ T, ∑ y ∈ T,
        (if (x ≤ t ∧ t < x + M) then 1 else 0) * (if (y ≤ t ∧ t < y + M) then 1 else 0) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [sq, Finset.card_filter, Finset.sum_mul_sum]
    _ = ∑ x ∈ T, ∑ y ∈ T, ∑ t ∈ Finset.Icc 1 (K + M),
        (if (x ≤ t ∧ t < x + M) then 1 else 0) * (if (y ≤ t ∧ t < y + M) then 1 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => hinner x hx y hy))
