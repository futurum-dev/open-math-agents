import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2
-- Credit: @futurum-dev

/-! Charging argument: every four-point line is the affine span of a two-element subset of G (when it
has three points outside U, by hypothesis) or of a two-element subset of U (otherwise at least two of
its four points lie in U, and two distinct points determine the line). So the set of four-point
lines is contained in the image of the two-element subsets of G and of U under the span map.

Source: The lemmas four_points and line_through are taken from the merged reduction file
reductions/Erdos101.erdos_101.R1.lean of this repository. -/

namespace OMA101Charge

open EuclideanGeometry
open scoped Classical

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem main (T G U : Finset ℝ²)
    (h : ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ G.card.choose 2 + U.card.choose 2 := by
  have hsub : linesWithPointsFor 4 (T : Set ℝ²) ⊆
      ↑((G.powersetCard 2 ∪ U.powersetCard 2).image
        (fun s : Finset ℝ² => affineSpan ℝ (s : Set ℝ²))) := by
    intro L hL
    rw [Finset.mem_coe, Finset.mem_image]
    by_cases h3 : 3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card
    · obtain ⟨a, ha, b, hb, hab, rfl⟩ := h L hL h3
      refine ⟨{a, b}, Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
        ⟨?_, Finset.card_pair hab⟩), ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · rw [Finset.mem_singleton.mp hx]; exact hb
      · simp
    · have h4 := four_points hL
      have hsplit := Finset.card_filter_add_card_filter_not (s := T.filter fun p => p ∈ L)
        (fun p => p ∉ U)
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
        (show 1 < ((T.filter fun p => p ∈ L).filter (fun p => ¬ p ∉ U)).card by omega)
      simp only [Finset.mem_filter, not_not] at hu hv
      refine ⟨{u, v}, Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
        ⟨?_, Finset.card_pair huv⟩), ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu.2
        · rw [Finset.mem_singleton.mp hx]; exact hv.2
      · simpa using line_through hL hu.1.2 hv.1.2 huv
  calc (linesWithPointsFor 4 (T : Set ℝ²)).ncard
      ≤ (↑((G.powersetCard 2 ∪ U.powersetCard 2).image
          (fun s : Finset ℝ² => affineSpan ℝ (s : Set ℝ²))) : Set (AffineSubspace ℝ ℝ²)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((G.powersetCard 2 ∪ U.powersetCard 2).image
          (fun s : Finset ℝ² => affineSpan ℝ (s : Set ℝ²))).card := Set.ncard_coe_finset _
    _ ≤ (G.powersetCard 2 ∪ U.powersetCard 2).card := Finset.card_image_le
    _ ≤ (G.powersetCard 2).card + (U.powersetCard 2).card := Finset.card_union_le _ _
    _ = G.card.choose 2 + U.card.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_powersetCard]

end OMA101Charge

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2.H1 :=
  fun T G U h => OMA101Charge.main T G U h
