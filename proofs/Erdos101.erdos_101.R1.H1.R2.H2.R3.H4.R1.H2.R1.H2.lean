import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1
-- Credit: @futurum-dev

/-! Choose t outside the finite set of slopes (q0 - p0) / (p1 - q1) of pairs of S, then s outside the finite set
of ratios (q1 - p1) / (x p - x q) where x p = p0 + t p1. -/

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H2 := by
  classical
  intro S
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² =>
      (pq.2 1 - pq.1 1) / ((pq.1 0 + t * pq.1 1) - (pq.2 0 + t * pq.2 1))))
  refine ⟨t, s, ?_⟩
  intro p hp q hq hpq
  have h1 : p 0 + t * p 1 ≠ q 0 + t * q 1 := by
    intro he
    by_cases h11 : p 1 = q 1
    · apply hpq
      have h00 : p 0 = q 0 := by rw [h11] at he; linarith
      ext i
      fin_cases i
      · exact h00
      · exact h11
    · apply ht
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h11
      show (q 0 - p 0) / (p 1 - q 1) = t
      rw [div_eq_iff hne]
      linarith
  refine ⟨h1, ?_⟩
  intro he
  apply hs
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  have hne : (p 0 + t * p 1) - (q 0 + t * q 1) ≠ 0 := sub_ne_zero.mpr h1
  show (q 1 - p 1) / ((p 0 + t * p 1) - (q 0 + t * q 1)) = s
  rw [div_eq_iff hne]
  linarith
