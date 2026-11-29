import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R22.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R22.H1.R2
-- Credit: @futurum-dev

/-! Greedy covering by translates. Put A = T - t in [1, L]. One step: for U in [1, L] some shift s in [0, 2L)
covers at least |U| |A| / (2L) points of U (double counting). After q = ceil(2 log^3 L) steps at most
L (1 - |A|/(2L))^q < L e^(-log L) = 1 points are uncovered (a covering shift s is at most 2L and is returned as 2L - s), and q <= 2 log^3 L + 1 <= log^4 L once log L >= 3. -/

theorem greedy_step_aux : ∀ (N : ℕ) (S U : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N →
    U ⊆ Finset.Icc 1 N →
    ∃ t : ℕ, ((U.filter fun x => x + N ∉ S.image (fun b => t + b)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N)) := by
  classical
  intro N S U hN hS hU
  have hfib : ∀ x ∈ U, ((Finset.range (2 * N)).filter
      (fun t => x + N ∈ S.image (fun b => t + b))).card = S.card := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hU hx)
    have he : (Finset.range (2 * N)).filter (fun t => x + N ∈ S.image (fun b => t + b))
        = S.image (fun b => x + N - b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨_, b, hb, h⟩
        exact ⟨b, hb, by omega⟩
      · rintro ⟨b, hb, h⟩
        have hb' := Finset.mem_Icc.mp (hS hb)
        exact ⟨by omega, b, hb, by omega⟩
    rw [he, Finset.card_image_of_injOn]
    intro b hb b' hb' h
    have h1 := Finset.mem_Icc.mp (hS hb)
    have h2 := Finset.mem_Icc.mp (hS hb')
    simp only at h
    omega
  have key : ∑ t ∈ Finset.range (2 * N),
      (U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card = U.card * S.card := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.range (2 * N)) (t := U) (fun t x => x + N ∈ S.image (fun b => t + b))
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
    rw [e, Finset.sum_congr rfl hfib]
    simp
  have hNR : (0 : ℝ) < 2 * N := by positivity
  have hcancel : (2 * (N : ℝ)) * ((U.card : ℝ) * S.card / (2 * N)) = U.card * S.card := by
    field_simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := Finset.range (2 * N))
    (f := fun _ => (U.card : ℝ) * S.card / (2 * N))
    (g := fun t => ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ))
    (Finset.nonempty_range_iff.mpr (by omega)) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum, key]
      push_cast
      rw [hcancel])
  refine ⟨t, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun x => x + N ∈ S.image (fun b => t + b))
  have hsplitR : ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ)
      + ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) = U.card := by
    exact_mod_cast hsplit
  have hring : (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N))
      = U.card - (U.card : ℝ) * S.card / (2 * N) := by ring
  rw [hring]
  show ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) ≤ _
  linarith

theorem iterate_seq_aux (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 N → ∃ s : ℕ → ℕ,
      ((U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * N)) ^ q := by
  classical
  have hδ : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    have h1 : (A.card : ℝ) ≤ N := by exact_mod_cast (by omega : A.card ≤ N)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  intro q
  induction q with
  | zero =>
    intro U hU
    exact ⟨fun _ => 0, by simp⟩
  | succ q ih =>
    intro U hU
    obtain ⟨s, hR⟩ := ih U hU
    obtain ⟨t, ht⟩ := greedy_step_aux N A
      (U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))) hN hA
      ((Finset.filter_subset _ _).trans hU)
    refine ⟨Function.update s q t, ?_⟩
    have hsub : U.filter (fun x => ∀ i < q + 1,
          x + N ∉ A.image (fun b => Function.update s q t i + b))
        ⊆ (U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1, fun i hi => ?_⟩, ?_⟩
      · have h := hx.2 i (by omega)
        rwa [Function.update_of_ne (by omega)] at h
      · have h := hx.2 q (by omega)
        rwa [Function.update_self] at h
    have h1 : ((U.filter (fun x => ∀ i < q + 1,
          x + N ∉ A.image (fun b => Function.update s q t i + b))).card : ℝ)
        ≤ (((U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans h1 (le_trans ht (le_trans (mul_le_mul_of_nonneg_right hR hδ) (le_of_eq ?_)))
    rw [pow_succ]
    ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2.H1 := by
  have hlog : Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 3, Filter.eventually_ge_atTop 1] with L hl hL1 t T hT hmass
  classical
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL1
  generalize hldef : Real.log (L : ℝ) = l at hl hmass
  have hA : T.image (fun y => y - t) ⊆ Finset.Icc 1 L := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have := Finset.mem_Ioc.mp (hT hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hAc : (T.image (fun y => y - t)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro y hy y' hy' h
    have h1 := Finset.mem_Ioc.mp (hT hy)
    have h2 := Finset.mem_Ioc.mp (hT hy')
    simp only at h
    omega
  have hl3 : (0 : ℝ) ≤ 2 * l ^ 3 := by positivity
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 2 * l ^ 3 ≤ (q : ℝ) ∧ (q : ℝ) < 2 * l ^ 3 + 1 :=
    ⟨⌈2 * l ^ 3⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one hl3⟩
  obtain ⟨s, hR⟩ := iterate_seq_aux L (T.image (fun y => y - t)) hL1 hA q
    (Finset.Icc 1 L) (subset_refl _)
  have hIcc : ((Finset.Icc 1 L).card : ℝ) = L := by
    rw [Nat.card_Icc]
    simp
  rw [hIcc, hAc] at hR
  have hTle : (T.card : ℝ) ≤ L := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc, hAc] at h0
    exact_mod_cast (by omega : T.card ≤ L)
  have hδle : 1 - (T.card : ℝ) / (2 * L) ≤ Real.exp (-((T.card : ℝ) / (2 * L))) := by
    have := Real.add_one_le_exp (-((T.card : ℝ) / (2 * L)))
    linarith
  have hδ0 : 0 ≤ 1 - (T.card : ℝ) / (2 * L) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hqδ : l < (q : ℝ) * ((T.card : ℝ) / (2 * L)) := by
    have e : (q : ℝ) * ((T.card : ℝ) / (2 * L)) = (q : ℝ) * T.card / (2 * L) := by
      ring
    rw [e, lt_div_iff₀ (by linarith)]
    have hT0 : (0 : ℝ) ≤ T.card := by positivity
    have h1 : l * (2 * L) < l * (2 * (l ^ (2 : ℕ) * T.card)) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h2 : l * (2 * (l ^ (2 : ℕ) * T.card)) = 2 * l ^ 3 * T.card := by ring
    have h3 : 2 * l ^ 3 * T.card ≤ (q : ℝ) * T.card := mul_le_mul_of_nonneg_right hq1 hT0
    linarith
  have hsmall : (((Finset.Icc 1 L).filter
      (fun x => ∀ i < q, x + L ∉ (T.image (fun y => y - t)).image (fun b => s i + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 L).filter
          (fun x => ∀ i < q, x + L ∉ (T.image (fun y => y - t)).image (fun b => s i + b))).card : ℝ)
        ≤ L * (1 - (T.card : ℝ) / (2 * L)) ^ q := hR
      _ ≤ L * Real.exp (-((T.card : ℝ) / (2 * L))) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle _) hLR.le
      _ = L * Real.exp ((q : ℝ) * (-((T.card : ℝ) / (2 * L)))) := by rw [Real.exp_nat_mul]
      _ < L * Real.exp (-l) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hLR
      _ = 1 := by
          rw [← hldef, Real.exp_neg, Real.exp_log hLR]
          field_simp
  have hzero : ((Finset.Icc 1 L).filter
      (fun x => ∀ i < q, x + L ∉ (T.image (fun y => y - t)).image (fun b => s i + b))) = ∅ := by
    have h : ((Finset.Icc 1 L).filter
        (fun x => ∀ i < q, x + L ∉ (T.image (fun y => y - t)).image (fun b => s i + b))).card < 1 := by
      exact_mod_cast hsmall
    exact Finset.card_eq_zero.mp (by omega)
  refine ⟨q, fun i => 2 * L - s i.val, ?_, fun x hx => ?_⟩
  · have h27 : (27 : ℝ) ≤ l ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hl 3
      norm_num at this
      linarith
    have h4 : l ^ (4 : ℕ) = l ^ 3 * l := by ring
    have h5 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ l ^ 3)
    rw [h4]
    linarith
  · by_contra hcon
    have hmem : x ∈ (Finset.Icc 1 L).filter
        (fun x => ∀ i < q, x + L ∉ (T.image (fun y => y - t)).image (fun b => s i + b)) := by
      refine Finset.mem_filter.mpr ⟨hx, fun i hi hin => hcon ?_⟩
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hin
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have := Finset.mem_Ioc.mp (hT hy)
      exact ⟨⟨i, hi⟩, y, hy, by have hbe2 : s i + (y - t) = x + L := hbe; have hx2 := Finset.mem_Icc.mp hx; show y + L = t + x + (2 * L - s i); omega⟩
    rw [hzero] at hmem
    simp at hmem
