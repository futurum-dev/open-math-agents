import OMAStatements.S_arxiv_2408_09910

-- Problem: equation (7.1) in the proof of Theorem B of Rodrigues and Gonçalves, On the dynamics of
-- rotating rank-one strange attractors families (arXiv 2408.09910)
-- Upstream: formal-conjectures statements/arxiv-2408.09910.lean (declaration OMA.S_arxiv_2408_09910.main)
-- Proof: the paper states (7.1) without proof. Positive multiples of an irrational rotation are dense
-- (integer multiples are dense, then add a multiple of a small Dirichlet return). A finite cover of the
-- circle by balls of radius δ/2 gives one N such that every δ-ball is hit by some n • a with 0 < n < N.
-- Uniform continuity of the homeomorphism e turns δ into τ, and the visit times are built greedily.

namespace OMA.P_arxiv_2408_09910

open OMA.S_arxiv_2408_09910

lemma pos_mult_near (a : ℝ) (ha : Irrational (a / (2 * Real.pi))) (y : OMA.S_arxiv_2408_09910.Circle) {ε : ℝ}
    (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ dist (n • (a : OMA.S_arxiv_2408_09910.Circle)) y < ε := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hd : DenseRange (· • (a : OMA.S_arxiv_2408_09910.Circle) : ℤ → OMA.S_arxiv_2408_09910.Circle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr ha
  obtain ⟨z, hz⟩ : ∃ z : ℤ, dist (z • (a : OMA.S_arxiv_2408_09910.Circle)) y < ε / 2 := by
    obtain ⟨z, h⟩ := hd.exists_dist_lt y (half_pos hε)
    exact ⟨z, by rw [dist_comm]; exact h⟩
  set K : ℕ := z.natAbs + 1 with hK
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.pi * K / (ε / 2))
  obtain ⟨j, hj, hjn⟩ := AddCircle.exists_norm_nsmul_le (a : OMA.S_arxiv_2408_09910.Circle) (n := m + 1) (by omega)
  have hj1 : 1 ≤ j := hj.1
  have hpos : 0 < z + (K * j : ℕ) := by
    have : (K : ℤ) ≤ (K * j : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right K hj1
    have : -z < (K : ℤ) := by rw [hK]; push_cast; have := neg_le_abs z; omega
    omega
  refine ⟨(z + (K * j : ℕ)).toNat, by omega, ?_⟩
  have hcast : (((z + (K * j : ℕ)).toNat : ℕ) : ℤ) = z + (K * j : ℕ) := Int.toNat_of_nonneg hpos.le
  have hsmul : ((z + (K * j : ℕ)).toNat) • (a : OMA.S_arxiv_2408_09910.Circle) = z • (a : OMA.S_arxiv_2408_09910.Circle) + K • (j • (a : OMA.S_arxiv_2408_09910.Circle)) := by
    rw [← natCast_zsmul, hcast, add_zsmul, natCast_zsmul, mul_smul]
  have hsmall : ‖K • (j • (a : OMA.S_arxiv_2408_09910.Circle))‖ < ε / 2 := by
    have h1 : ‖K • (j • (a : OMA.S_arxiv_2408_09910.Circle))‖ ≤ K * ‖j • (a : OMA.S_arxiv_2408_09910.Circle)‖ := norm_nsmul_le
    have hm2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have h2 : (K : ℝ) * ‖j • (a : OMA.S_arxiv_2408_09910.Circle)‖ ≤ K * (2 * Real.pi / ((m + 1 + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hjn (by positivity)
    have h3 : (K : ℝ) * (2 * Real.pi / ((m + 1 + 1 : ℕ) : ℝ)) < ε / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hm2]
      rw [div_lt_iff₀ (half_pos hε)] at hm
      have : (m : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [half_pos hε]
    linarith
  rw [hsmul]
  calc dist (z • (a : OMA.S_arxiv_2408_09910.Circle) + K • (j • (a : OMA.S_arxiv_2408_09910.Circle))) y
      ≤ dist (z • (a : OMA.S_arxiv_2408_09910.Circle) + K • (j • (a : OMA.S_arxiv_2408_09910.Circle))) (z • (a : OMA.S_arxiv_2408_09910.Circle)) +
          dist (z • (a : OMA.S_arxiv_2408_09910.Circle)) y := dist_triangle _ _ _
    _ = ‖K • (j • (a : OMA.S_arxiv_2408_09910.Circle))‖ + dist (z • (a : OMA.S_arxiv_2408_09910.Circle)) y := by
        rw [dist_eq_norm (z • (a : OMA.S_arxiv_2408_09910.Circle) + _), add_sub_cancel_left]
    _ < ε / 2 + ε / 2 := add_lt_add hsmall hz
    _ = ε := add_halves ε

lemma uniform_N (a : ℝ) (ha : Irrational (a / (2 * Real.pi))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ y : OMA.S_arxiv_2408_09910.Circle, ∃ n : ℕ, 0 < n ∧ n < N ∧ dist (n • (a : OMA.S_arxiv_2408_09910.Circle)) y < δ := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨t, -, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := OMA.S_arxiv_2408_09910.Circle)) (half_pos hδ)
  choose f hf0 hf using fun c : OMA.S_arxiv_2408_09910.Circle => pos_mult_near a ha c (half_pos hδ)
  refine ⟨htf.toFinset.sup f + 1, fun y => ?_⟩
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ y))
  refine ⟨f c, hf0 c, Nat.lt_succ_of_le (Finset.le_sup (htf.mem_toFinset.mpr hc)), ?_⟩
  calc dist (f c • (a : OMA.S_arxiv_2408_09910.Circle)) y ≤ dist (f c • (a : OMA.S_arxiv_2408_09910.Circle)) c + dist c y := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hf c) (by rw [dist_comm]; exact hyc)
    _ = δ := add_halves δ

end OMA.P_arxiv_2408_09910

open OMA.S_arxiv_2408_09910 OMA.P_arxiv_2408_09910 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) τ hτ
  obtain ⟨N, hN⟩ := uniform_N a ha hδ
  choose f hf0 hfN hf using hN
  refine ⟨N, fun r s => ?_⟩
  let c : OMA.S_arxiv_2408_09910.Circle := e.symm s
  let v : ℕ → ℕ := fun j => Nat.rec (f (c - r)) (fun _ w => w + f (c - r - w • (a : OMA.S_arxiv_2408_09910.Circle))) j
  have hv0 : v 0 = f (c - r) := rfl
  have hvs : ∀ j, v (j + 1) = v j + f (c - r - v j • (a : OMA.S_arxiv_2408_09910.Circle)) := fun j => rfl
  have key : ∀ j, dist (r + v j • (a : OMA.S_arxiv_2408_09910.Circle)) c < δ := by
    intro j
    cases j with
    | zero =>
      have h := hf (c - r)
      rw [hv0]
      rw [dist_eq_norm] at h ⊢
      convert h using 2
      abel
    | succ j =>
      have h := hf (c - r - v j • (a : OMA.S_arxiv_2408_09910.Circle))
      rw [hvs, add_smul]
      rw [dist_eq_norm] at h ⊢
      convert h using 2
      abel
  refine ⟨v, by rw [hv0]; exact hf0 _, by rw [hv0]; exact hfN _,
    strictMono_nat_of_lt_succ fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hvs]
    have := hf0 (c - r - v j • (a : OMA.S_arxiv_2408_09910.Circle))
    omega
  · rw [hvs]
    have := hfN (c - r - v j • (a : OMA.S_arxiv_2408_09910.Circle))
    omega
  · have h := hδe (key j)
    simpa [c] using h
