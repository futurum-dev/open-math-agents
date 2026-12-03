import OMAStatements.S_mo_126897
import Mathlib

/-!
Disproof of the statement in PR #135932 (another account): on the class of complete, connected,
locally connected metric spaces the topology is NOT determined by the connected subsets.

Counterexample: the hedgehog with countably many infinite spines. A point is a pair `(n, t)`
(spine `n`, parameter `t ≥ 0`), all points with `t = 0` being identified with the centre. For
positive weights `w` put `ρ(n, t) = w n * t` and let the distance be `|ρ p - ρ q|` on a common
spine and `ρ p + ρ q` otherwise. Every such metric is complete, connected and locally connected
(balls are connected), and the connected subsets do not depend on `w`: a connected set avoiding
the centre lies in one spine, and a connected set through the centre is the union of its traces
on the closed spines, each of which is the continuous image of the whole set under the
retraction onto that spine. But the weights `w n = 1` and `w n = n + 1` give different
topologies: the unit ball around the centre for the second metric is not a neighbourhood of the
centre for the first.
-/

open Set Filter Topology

namespace OMA.CE126897

/-- Carrier of the hedgehog with countably many infinite spines: `(n, t)` is the point at
parameter `t ≥ 0` on spine `n`, and the centre is `(0, 0)`. -/
abbrev H : Type := {p : ℕ × ℝ // 0 ≤ p.2 ∧ (p.2 = 0 → p.1 = 0)}

/-- The same carrier, to be given the metric in which spine `n` is scaled by `w n`. -/
def HW (_w : ℕ → ℝ) : Type := H

variable {w : ℕ → ℝ}

def nn (p : HW w) : ℕ := (show H from p).1.1

def tt (p : HW w) : ℝ := (show H from p).1.2

/-- Distance to the centre. -/
noncomputable def rho (p : HW w) : ℝ := w (nn p) * tt p

lemma tt_nonneg (p : HW w) : 0 ≤ tt p := (show H from p).2.1

lemma nn_eq_zero (p : HW w) (h : tt p = 0) : nn p = 0 := (show H from p).2.2 h

lemma ext' (p q : HW w) (h1 : nn p = nn q) (h2 : tt p = tt q) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

/-- The point at parameter `t` on spine `n` (the centre if `t ≤ 0`). -/
noncomputable def gam (w : ℕ → ℝ) (n : ℕ) (t : ℝ) : HW w :=
  (show H from ⟨(if 0 < t then n else 0, max t 0), le_max_right _ _, fun h => by
    have h' : max t 0 = 0 := h
    show (if 0 < t then n else 0) = 0
    by_cases ht : 0 < t
    · exfalso
      rw [max_eq_left ht.le] at h'
      linarith
    · rw [if_neg ht]⟩)

lemma nn_gam (n : ℕ) (t : ℝ) : nn (gam w n t) = if 0 < t then n else 0 := rfl

lemma tt_gam (n : ℕ) (t : ℝ) : tt (gam w n t) = max t 0 := rfl

lemma gam_self (p : HW w) : gam w (nn p) (tt p) = p := by
  apply ext'
  · rw [nn_gam]
    split_ifs with h
    · rfl
    · exact (nn_eq_zero p (le_antisymm (not_lt.1 h) (tt_nonneg p))).symm
  · rw [tt_gam]
    exact max_eq_left (tt_nonneg p)

variable [hw : Fact (∀ n, 0 < w n)]

lemma rho_nonneg (p : HW w) : 0 ≤ rho p := mul_nonneg (hw.out _).le (tt_nonneg p)

lemma tt_of_rho (p : HW w) (h : rho p = 0) : tt p = 0 := by
  have h1 := hw.out (nn p)
  unfold rho at h
  rcases mul_eq_zero.1 h with h2 | h2
  · linarith
  · exact h2

noncomputable instance instMetric : MetricSpace (HW w) where
  dist p q := if nn p = nn q then |rho p - rho q| else rho p + rho q
  dist_self p := by simp
  dist_comm p q := by
    by_cases h : nn p = nn q
    · rw [if_pos h, if_pos h.symm, abs_sub_comm]
    · rw [if_neg h, if_neg (Ne.symm h), add_comm]
  dist_triangle p q r := by
    have hp := rho_nonneg p
    have hq := rho_nonneg q
    have hr := rho_nonneg r
    have a1 := le_abs_self (rho p - rho q)
    have a2 := neg_abs_le (rho p - rho q)
    have a3 := le_abs_self (rho q - rho r)
    have a4 := neg_abs_le (rho q - rho r)
    show (if nn p = nn r then |rho p - rho r| else rho p + rho r) ≤
      (if nn p = nn q then |rho p - rho q| else rho p + rho q) +
        (if nn q = nn r then |rho q - rho r| else rho q + rho r)
    split_ifs with h1 h2 h3 <;>
      first
        | exact abs_sub_le _ _ _
        | (exfalso; omega)
        | (rw [abs_le]; constructor <;> linarith)
        | linarith
  eq_of_dist_eq_zero {p q} h := by
    change (if nn p = nn q then |rho p - rho q| else rho p + rho q) = 0 at h
    split_ifs at h with h1
    · have h2 : rho p = rho q := sub_eq_zero.1 (abs_eq_zero.1 h)
      apply ext' _ _ h1
      have h3 := hw.out (nn q)
      unfold rho at h2
      rw [h1] at h2
      exact mul_left_cancel₀ h3.ne' h2
    · exfalso
      have hp := rho_nonneg p
      have hq := rho_nonneg q
      have tp := tt_of_rho p (by linarith)
      have tq := tt_of_rho q (by linarith)
      exact h1 ((nn_eq_zero p tp).trans (nn_eq_zero q tq).symm)

lemma dist_def (p q : HW w) :
    dist p q = if nn p = nn q then |rho p - rho q| else rho p + rho q := rfl

/-- The centre. -/
noncomputable def cen (w : ℕ → ℝ) : HW w := gam w 0 0

lemma nn_cen : nn (cen w) = 0 := by simp [cen, nn_gam]

lemma tt_cen : tt (cen w) = 0 := by simp [cen, tt_gam]

lemma rho_cen : rho (cen w) = 0 := by simp [rho, tt_cen]

lemma dist_cen (p : HW w) : dist p (cen w) = rho p := by
  rw [dist_def, rho_cen, nn_cen]
  split_ifs
  · rw [sub_zero, abs_of_nonneg (rho_nonneg p)]
  · rw [add_zero]

lemma rho_lip (p q : HW w) : |rho p - rho q| ≤ dist p q := by
  rw [dist_def]
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    constructor <;> linarith [rho_nonneg p, rho_nonneg q]

lemma rho_gam (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : rho (gam w n t) = w n * t := by
  unfold rho
  rw [nn_gam, tt_gam, max_eq_left ht]
  split_ifs with h
  · rfl
  · have : t = 0 := le_antisymm (not_lt.1 h) ht
    rw [this, mul_zero, mul_zero]

instance instComplete : CompleteSpace (HW w) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hlip : LipschitzWith 1 (fun p : HW w => rho p) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact rho_lip p q
  have hcau : CauchySeq fun k => rho (u k) := hlip.uniformContinuous.comp_cauchySeq hu
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcau
  have hT0 : 0 ≤ T := ge_of_tendsto' hT fun k => rho_nonneg (u k)
  rcases hT0.eq_or_lt with h0 | hpos
  · refine ⟨cen w, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_cen]
    rw [h0]
    exact hT
  · rw [Metric.tendsto_atTop] at hT
    obtain ⟨N1, hN1⟩ := hT (T / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := (Metric.cauchySeq_iff.1 hu) (T / 2) (by linarith)
    have hsame : ∀ k, max N1 N2 ≤ k → nn (u k) = nn (u (max N1 N2)) := by
      intro k hk
      by_contra hne
      have h1 := hN2 k (le_trans (le_max_right _ _) hk) (max N1 N2) (le_max_right _ _)
      rw [dist_def, if_neg hne] at h1
      have h2 := hN1 k (le_trans (le_max_left _ _) hk)
      have h3 := hN1 (max N1 N2) (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at h2 h3
      linarith
    have hwn := hw.out (nn (u (max N1 N2)))
    have hTw : 0 < T / w (nn (u (max N1 N2))) := div_pos hpos hwn
    refine ⟨gam w (nn (u (max N1 N2))) (T / w (nn (u (max N1 N2)))), ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N3, hN3⟩ := hT ε hε
    refine ⟨max N3 (max N1 N2), fun k hk => ?_⟩
    have hk1 := hsame k (le_trans (le_max_right _ _) hk)
    have hk3 := hN3 k (le_trans (le_max_left _ _) hk)
    rw [dist_def, nn_gam, if_pos hTw, if_pos hk1, rho_gam _ _ hTw.le, mul_div_cancel₀ _ hwn.ne']
    rwa [Real.dist_eq] at hk3

lemma rho_gam' (n : ℕ) (t : ℝ) : rho (gam w n t) = w n * max t 0 := by
  unfold rho
  rw [nn_gam, tt_gam]
  split_ifs with h
  · rfl
  · rw [max_eq_right (not_lt.1 h), mul_zero, mul_zero]

lemma gam_zero (n : ℕ) : gam w n 0 = cen w := by
  apply ext' <;> simp [nn_gam, tt_gam, cen]

lemma gam_dist_le (n : ℕ) (s t : ℝ) : dist (gam w n s) (gam w n t) ≤ w n * |s - t| := by
  have hn := hw.out n
  rw [dist_def, rho_gam', rho_gam']
  split_ifs with h
  · rw [← mul_sub, abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hn.le
  · rw [nn_gam, nn_gam] at h
    by_cases hs : 0 < s <;> by_cases ht : 0 < t
    · rw [if_pos hs, if_pos ht] at h
      exact absurd rfl h
    · rw [max_eq_left hs.le, max_eq_right (not_lt.1 ht), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) hn.le
    · rw [max_eq_right (not_lt.1 hs), max_eq_left ht.le, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith)]; linarith) hn.le
    · rw [if_neg hs, if_neg ht] at h
      exact absurd rfl h

lemma gam_cont (n : ℕ) : Continuous (gam w n) := by
  have h : LipschitzWith ⟨w n, (hw.out n).le⟩ (gam w n) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.dist_eq]
      exact gam_dist_le n s t
  exact h.continuous

instance instConn : ConnectedSpace (HW w) where
  isPreconnected_univ := by
    have hpre : IsPreconnected (⋃ n : ℕ, range (gam w n)) :=
      isPreconnected_iUnion ⟨cen w, mem_iInter.2 fun n => ⟨0, gam_zero n⟩⟩
        fun n => isPreconnected_range (gam_cont n)
    have huniv : (⋃ n : ℕ, range (gam w n)) = univ :=
      eq_univ_of_forall fun p => mem_iUnion.2 ⟨nn p, tt p, gam_self p⟩
    rwa [huniv] at hpre
  toNonempty := ⟨cen w⟩

lemma ball_preconn (x : HW w) (ε : ℝ) : IsPreconnected (Metric.ball x ε) := by
  apply isPreconnected_of_forall x
  intro y hy
  rw [Metric.mem_ball] at hy
  by_cases h : nn x = nn y
  · refine ⟨gam w (nn x) '' uIcc (tt x) (tt y), ?_, ⟨tt x, left_mem_uIcc, gam_self x⟩,
      ⟨tt y, right_mem_uIcc, by rw [h]; exact gam_self y⟩,
      isPreconnected_uIcc.image _ (gam_cont _).continuousOn⟩
    rintro _ ⟨r, hr, rfl⟩
    rw [Metric.mem_ball]
    have hyx : dist y x = w (nn x) * |tt y - tt x| := by
      rw [dist_def, if_pos h.symm]
      unfold rho
      rw [← h, ← mul_sub, abs_mul, abs_of_pos (hw.out _)]
    calc dist (gam w (nn x) r) x = dist (gam w (nn x) r) (gam w (nn x) (tt x)) := by
          rw [gam_self x]
      _ ≤ w (nn x) * |r - tt x| := gam_dist_le _ _ _
      _ ≤ w (nn x) * |tt y - tt x| :=
          mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) (hw.out _).le
      _ = dist y x := hyx.symm
      _ < ε := hy
  · have hd : dist y x = rho y + rho x := by rw [dist_def, if_neg (Ne.symm h)]
    refine ⟨gam w (nn x) '' Icc 0 (tt x) ∪ gam w (nn y) '' Icc 0 (tt y), ?_,
      Or.inl ⟨tt x, ⟨tt_nonneg x, le_rfl⟩, gam_self x⟩,
      Or.inr ⟨tt y, ⟨tt_nonneg y, le_rfl⟩, gam_self y⟩, ?_⟩
    · rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · rw [Metric.mem_ball]
        have hwx := hw.out (nn x)
        calc dist (gam w (nn x) r) x = dist (gam w (nn x) r) (gam w (nn x) (tt x)) := by
              rw [gam_self x]
          _ ≤ w (nn x) * |r - tt x| := gam_dist_le _ _ _
          _ ≤ rho x := by
              rw [abs_of_nonpos (by linarith [hr.2])]
              unfold rho
              nlinarith [hr.1]
          _ < ε := by linarith [rho_nonneg y]
      · rw [Metric.mem_ball]
        have hwy := hw.out (nn y)
        calc dist (gam w (nn y) r) x ≤ dist (gam w (nn y) r) (cen w) + dist (cen w) x :=
              dist_triangle _ _ _
          _ = w (nn y) * r + rho x := by rw [dist_cen, dist_comm, dist_cen, rho_gam _ _ hr.1]
          _ ≤ rho y + rho x := by
              unfold rho
              nlinarith [hr.2]
          _ < ε := by rw [← hd]; exact hy
    · exact IsPreconnected.union (cen w) ⟨0, ⟨le_rfl, tt_nonneg x⟩, gam_zero _⟩
        ⟨0, ⟨le_rfl, tt_nonneg y⟩, gam_zero _⟩
        (isPreconnected_Icc.image _ (gam_cont _).continuousOn)
        (isPreconnected_Icc.image _ (gam_cont _).continuousOn)

instance instLocConn : LocallyConnectedSpace (HW w) :=
  locallyConnectedSpace_of_connected_bases (fun x ε => Metric.ball x ε) (fun _ ε => 0 < ε)
    (fun _ => Metric.nhds_basis_ball) (fun x ε _ => ball_preconn x ε)

/-- `p` lies on the closed spine `n` (the centre lies on every spine). -/
def onSpine (n : ℕ) (p : HW w) : Prop := nn p = n ∨ tt p = 0

lemma gam_on (n : ℕ) (p : HW w) (hp : onSpine n p) : gam w n (tt p) = p := by
  rcases hp with h | h
  · rw [← h]
    exact gam_self p
  · apply ext'
    · rw [nn_gam, h, if_neg (lt_irrefl _)]
      exact (nn_eq_zero p h).symm
    · rw [tt_gam, h, max_self]

lemma rho_on (n : ℕ) (p : HW w) (hp : onSpine n p) : rho p = w n * tt p := by
  rcases hp with h | h
  · unfold rho
    rw [h]
  · unfold rho
    rw [h, mul_zero, mul_zero]

lemma rho_cont : Continuous (fun p : HW w => rho p) := by
  have hlip : LipschitzWith 1 (fun p : HW w => rho p) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact rho_lip p q
  exact hlip.continuous

lemma tt_contOn (n : ℕ) : ContinuousOn (fun p : HW w => tt p) {p : HW w | onSpine n p} := by
  have h1 : Continuous (fun p : HW w => rho p / w n) := rho_cont.div_const _
  refine h1.continuousOn.congr fun p hp => ?_
  have hn := hw.out n
  show tt p = rho p / w n
  rw [rho_on n p hp]
  field_simp

/-- The retraction onto the closed spine `n`. -/
noncomputable def retr (n : ℕ) (p : HW w) : HW w := if nn p = n then p else cen w

lemma retr_cont (n : ℕ) : Continuous (retr (w := w) n) := by
  have h : LipschitzWith 1 (retr (w := w) n) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [NNReal.coe_one, one_mul]
      unfold retr
      by_cases hp : nn p = n <;> by_cases hq : nn q = n
      · rw [if_pos hp, if_pos hq]
      · rw [if_pos hp, if_neg hq, dist_cen, dist_def, if_neg (by rw [hp]; exact Ne.symm hq)]
        linarith [rho_nonneg q]
      · rw [if_neg hp, if_pos hq, dist_comm, dist_cen, dist_def, if_neg (by rw [hq]; exact hp)]
        linarith [rho_nonneg p]
      · rw [if_neg hp, if_neg hq, dist_self]
        exact dist_nonneg
  exact h.continuous

lemma isOpen_spines (P : ℕ → Prop) : IsOpen {p : HW w | P (nn p) ∧ 0 < tt p} := by
  rw [Metric.isOpen_iff]
  intro p hp
  have hwp := hw.out (nn p)
  have hrp : 0 < rho p := mul_pos hwp hp.2
  refine ⟨rho p, hrp, fun q hq => ?_⟩
  rw [Metric.mem_ball, dist_def] at hq
  have hrq := rho_nonneg q
  by_cases hnq : nn q = nn p
  · rw [if_pos hnq] at hq
    refine ⟨by rw [hnq]; exact hp.1, ?_⟩
    rcases (tt_nonneg q).eq_or_lt with h0 | h0
    · exfalso
      have : rho q = 0 := by
        unfold rho
        rw [← h0, mul_zero]
      rw [this, zero_sub, abs_neg, abs_of_pos hrp] at hq
      exact lt_irrefl _ hq
    · exact h0
  · rw [if_neg hnq] at hq
    linarith

end OMA.CE126897

namespace OMA.CE126897

/-- A set of the carrier, viewed in the metric space with weights `w`. -/
def castSet (w : ℕ → ℝ) (S : Set H) : Set (HW w) := S

/-- A point, viewed in the metric space with other weights. -/
def tr (w w' : ℕ → ℝ) (p : HW w) : HW w' := p

/-- The trace of `S` on the closed spine `n`. -/
def pieceSet (S : Set H) (n : ℕ) : Set H := {p : H | p ∈ S ∧ (p.1.1 = n ∨ p.1.2 = 0)}

lemma single_spine (w w' : ℕ → ℝ) [Fact (∀ n, 0 < w n)] [Fact (∀ n, 0 < w' n)] (S : Set H)
    (n : ℕ) (hsub : ∀ p : HW w, p ∈ castSet w S → onSpine n p)
    (hS : IsPreconnected (castSet w S)) : IsPreconnected (castSet w' S) := by
  have h1 : IsPreconnected ((fun p : HW w => tt p) '' castSet w S) :=
    hS.image _ ((tt_contOn n).mono hsub)
  have h2 : IsPreconnected (gam w' n '' ((fun p : HW w => tt p) '' castSet w S)) :=
    h1.image _ (gam_cont n).continuousOn
  have h3 : gam w' n '' ((fun p : HW w => tt p) '' castSet w S) = castSet w' S := by
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have e : gam w n (tt q) = q := gam_on n q (hsub q hq)
      have e' : gam w' n (tt q) = tr w w' q := congrArg (tr w w') e
      show gam w' n (tt q) ∈ castSet w' S
      rw [e']
      exact hq
    · intro hp
      exact ⟨tt p, ⟨tr w' w p, hp, rfl⟩, gam_on (w := w') n p (hsub (tr w' w p) hp)⟩
  rw [h3] at h2
  exact h2

lemma conn_transfer (w w' : ℕ → ℝ) [Fact (∀ n, 0 < w n)] [Fact (∀ n, 0 < w' n)] (S : Set H)
    (hS : IsConnected (castSet w S)) : IsConnected (castSet w' S) := by
  refine ⟨hS.1, ?_⟩
  by_cases hc : cen w ∈ castSet w S
  · have hpiece : ∀ n : ℕ, IsPreconnected (castSet w' (pieceSet S n)) := by
      intro n
      apply single_spine w w' (pieceSet S n) n (fun p hp => hp.2)
      have himg : retr (w := w) n '' castSet w S = castSet w (pieceSet S n) := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          unfold retr
          by_cases hpn : nn p = n
          · rw [if_pos hpn]
            exact ⟨hp, Or.inl hpn⟩
          · rw [if_neg hpn]
            exact ⟨hc, Or.inr tt_cen⟩
        · rintro ⟨hq, hq2⟩
          rcases hq2 with h | h
          · exact ⟨q, hq, by unfold retr; exact if_pos h⟩
          · have hqc : q = cen w :=
              ext' _ _ ((nn_eq_zero q h).trans nn_cen.symm) (h.trans tt_cen.symm)
            refine ⟨cen w, hc, ?_⟩
            rw [hqc]
            unfold retr
            split_ifs <;> rfl
      rw [← himg]
      exact hS.2.image _ (retr_cont n).continuousOn
    have hunion : castSet w' S = ⋃ n : ℕ, castSet w' (pieceSet S n) := by
      ext p
      constructor
      · intro hp
        exact mem_iUnion.2 ⟨nn p, hp, Or.inl rfl⟩
      · intro hp
        obtain ⟨n, hn⟩ := mem_iUnion.1 hp
        exact hn.1
    rw [hunion]
    exact isPreconnected_iUnion ⟨cen w', mem_iInter.2 fun n => ⟨hc, Or.inr tt_cen⟩⟩ hpiece
  · obtain ⟨p0, hp0⟩ := hS.1
    have hpos : ∀ p : HW w, p ∈ castSet w S → 0 < tt p := by
      intro p hp
      rcases (tt_nonneg p).eq_or_lt with h0 | h0
      · exfalso
        apply hc
        have hpc : p = cen w :=
          ext' _ _ ((nn_eq_zero p h0.symm).trans nn_cen.symm) (h0.symm.trans tt_cen.symm)
        rw [← hpc]
        exact hp
      · exact h0
    have hU := isOpen_spines (w := w) (fun m => m = nn p0)
    have hV := isOpen_spines (w := w) (fun m => m ≠ nn p0)
    have hdisj : Disjoint {p : HW w | nn p = nn p0 ∧ 0 < tt p}
        {p : HW w | nn p ≠ nn p0 ∧ 0 < tt p} := by
      rw [Set.disjoint_left]
      intro p hp hp'
      exact hp'.1 hp.1
    have hcover : castSet w S ⊆ {p : HW w | nn p = nn p0 ∧ 0 < tt p} ∪
        {p : HW w | nn p ≠ nn p0 ∧ 0 < tt p} := by
      intro p hp
      by_cases hpn : nn p = nn p0
      · exact Or.inl ⟨hpn, hpos p hp⟩
      · exact Or.inr ⟨hpn, hpos p hp⟩
    have hsub : ∀ p : HW w, p ∈ castSet w S → onSpine (nn p0) p := by
      rcases hS.2.subset_or_subset hU hV hdisj hcover with h | h
      · intro p hp
        exact Or.inl (h hp).1
      · exact absurd rfl (h hp0).1
    exact single_spine w w' S (nn p0) hsub hS.2

noncomputable def w1 : ℕ → ℝ := fun _ => 1

noncomputable def w2 : ℕ → ℝ := fun n => (n : ℝ) + 1

instance f1 : Fact (∀ n, 0 < w1 n) := ⟨fun _ => one_pos⟩

instance f2 : Fact (∀ n, 0 < w2 n) := ⟨fun n => by unfold w2; positivity⟩

/-- The two metrics on the common carrier. -/
noncomputable def m1 : MetricSpace H := instMetric (w := w1)

noncomputable def m2 : MetricSpace H := instMetric (w := w2)

/-- The unit ball around the centre for the second metric. -/
def BB : Set H := {p : H | rho (w := w2) p < 1}

lemma BB_open2 : @IsOpen H m2.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace BB := by
  have e : castSet w2 BB = Metric.ball (cen w2) 1 := by
    ext p
    rw [Metric.mem_ball, dist_cen]
    rfl
  have h : IsOpen (castSet w2 BB) := by
    rw [e]
    exact Metric.isOpen_ball
  exact h

lemma BB_not_open1 (h : @IsOpen H m1.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace BB) :
    False := by
  have h' : IsOpen (castSet w1 BB) := h
  rw [Metric.isOpen_iff] at h'
  have hc : cen w1 ∈ castSet w1 BB := by
    show rho (w := w2) (cen w2) < 1
    rw [rho_cen]
    exact one_pos
  obtain ⟨ε, hε, hsub⟩ := h' (cen w1) hc
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / ε)
  have hq1 : gam w1 n (ε / 2) ∈ Metric.ball (cen w1) ε := by
    rw [Metric.mem_ball, dist_cen, rho_gam _ _ (by positivity)]
    unfold w1
    linarith
  have hq2 := hsub hq1
  have hq3 : rho (w := w2) (gam w2 n (ε / 2)) < 1 := hq2
  rw [rho_gam _ _ (by positivity)] at hq3
  unfold w2 at hq3
  have h4 : 2 ≤ (n : ℝ) * ε := by
    rw [div_le_iff₀ hε] at hn
    exact hn
  nlinarith

end OMA.CE126897

open OMA.CE126897

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro h
  have htop := h H m1 m2 (instComplete (w := w1)) (instConn (w := w1)) (instLocConn (w := w1))
    (instComplete (w := w2)) (instConn (w := w2)) (instLocConn (w := w2))
    (fun s => ⟨conn_transfer w1 w2 s, conn_transfer w2 w1 s⟩)
  exact BB_not_open1
    ((congrArg (fun τ : TopologicalSpace H => @IsOpen H τ BB) htop).mpr BB_open2)
