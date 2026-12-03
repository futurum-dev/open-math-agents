import OMAStatements.S_mo_86468
import Mathlib

/-!
Disproof of the statement in PR #139086 (another account).

Counterexample: the infinite dihedral group `G = DihedralGroup 0` (elements `r k`, `sr k`, `k : ℤ`),
`f` the indicator of `A = {r k, sr k : k ≥ 0}`, and the left-invariant mean
`lam g = (L (k ↦ g (r k)) + L (k ↦ g (sr k))) / 2`, where `L` is a shift-invariant mean on bounded
functions on `ℤ` (standard part, along the hyperfilter, of the Cesàro averages over `0, …, j-1`).
Then `lam f = 1`, and for the point mass `μ = δ₁` the functional takes the value `lam f = 1`.
For a right-invariant mean `ρ` the functional takes the value `ρ f`, and `ρ f ≤ 1/2` because
`A` and its right translate `A * sr (-1) = {r k, sr k : k ≤ -1}` are disjoint. So no right-invariant
mean maximizes the functional.
-/

namespace OMA.CE86468

open Filter Topology

/-- Cesàro average of `u` over `0, …, j-1`. -/
noncomputable def avg (u : ℤ → ℝ) (j : ℕ) : ℝ := (∑ k ∈ Finset.range j, u k) / j

/-- Bounded functions on `ℤ`. -/
def B (u : ℤ → ℝ) : Prop := ∃ C : ℝ, ∀ k, |u k| ≤ C

/-- The mean on bounded functions on `ℤ`. -/
noncomputable def L (u : ℤ → ℝ) : ℝ := Hyperreal.st (Hyperreal.ofSeq (avg u))

lemma avg_abs_le {u : ℤ → ℝ} {C : ℝ} (hC : ∀ k, |u k| ≤ C) (j : ℕ) : |avg u j| ≤ C := by
  rw [avg, abs_div, Nat.abs_cast]
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa using (abs_nonneg _).trans (hC 0)
  · rw [div_le_iff₀ (by positivity)]
    calc |∑ k ∈ Finset.range j, u k| ≤ ∑ k ∈ Finset.range j, |u k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range j, C := Finset.sum_le_sum (fun k _ => hC k)
      _ = C * j := by simp [mul_comm]

lemma ni {s : ℕ → ℝ} {C : ℝ} (h : ∀ j, |s j| ≤ C) : ¬ Hyperreal.Infinite (Hyperreal.ofSeq s) := by
  refine Hyperreal.not_infinite_iff_exist_lt_gt.2 ⟨-C - 1, C + 1, ?_, ?_⟩
  · exact Hyperreal.ofSeq_lt_ofSeq.2 (Eventually.of_forall fun j => by
      have := abs_le.1 (h j); linarith)
  · exact Hyperreal.ofSeq_lt_ofSeq.2 (Eventually.of_forall fun j => by
      have := abs_le.1 (h j); linarith)

lemma niB {u : ℤ → ℝ} (h : B u) : ¬ Hyperreal.Infinite (Hyperreal.ofSeq (avg u)) := by
  obtain ⟨C, hC⟩ := h
  exact ni (avg_abs_le hC)

lemma L_add {u v : ℤ → ℝ} (hu : B u) (hv : B v) : L (u + v) = L u + L v := by
  have h : avg (u + v) = avg u + avg v := by
    funext j; simp [avg, Finset.sum_add_distrib, add_div]
  have h2 : Hyperreal.ofSeq (avg (u + v)) = Hyperreal.ofSeq (avg u) + Hyperreal.ofSeq (avg v) := by
    rw [h]; rfl
  rw [L, h2, Hyperreal.st_add (niB hu) (niB hv)]; rfl

lemma L_smul (c : ℝ) {u : ℤ → ℝ} (hu : B u) : L (c • u) = c * L u := by
  have h : avg (c • u) = fun j => c * avg u j := by
    funext j; simp only [avg, Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, mul_div_assoc]
  have h2 : Hyperreal.ofSeq (avg (c • u)) = (c : ℝ*) * Hyperreal.ofSeq (avg u) := by
    rw [h]; rfl
  rw [L, h2, Hyperreal.st_mul (Hyperreal.not_infinite_real c) (niB hu), Hyperreal.st_id_real]; rfl

lemma L_nonneg {u : ℤ → ℝ} (hu : B u) (h0 : ∀ k, 0 ≤ u k) : 0 ≤ L u := by
  have h : (0 : ℝ*) ≤ Hyperreal.ofSeq (avg u) :=
    Hyperreal.ofSeq_le_ofSeq.2 (Eventually.of_forall fun j =>
      div_nonneg (Finset.sum_nonneg fun k _ => h0 k) (Nat.cast_nonneg j))
  have := Hyperreal.st_le_of_le Hyperreal.not_infinite_zero (niB hu) h
  have h0' : Hyperreal.st 0 = 0 := by simpa using Hyperreal.st_id_real 0
  rw [h0'] at this
  exact this

lemma L_eq_of_tendsto {u v : ℤ → ℝ} (hu : B u) (hv : B v)
    (h : Tendsto (fun j => avg u j - avg v j) atTop (𝓝 0)) : L u = L v := by
  have h1 := (Hyperreal.isSt_st' (niB hu)).sub (Hyperreal.isSt_st' (niB hv))
  have h2 : Hyperreal.IsSt (Hyperreal.ofSeq (avg u) - Hyperreal.ofSeq (avg v)) 0 :=
    Hyperreal.isSt_of_tendsto h
  have := h1.unique h2
  unfold L; linarith

lemma L_one {u : ℤ → ℝ} (h : ∀ k : ℕ, u k = 1) : L u = 1 := by
  refine Hyperreal.IsSt.st_eq (Hyperreal.isSt_of_tendsto ?_)
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun j hj => ?_⟩)
  have : (j : ℝ) ≠ 0 := by positivity
  simp [avg, h, this]

lemma L_shift1 {u : ℤ → ℝ} (hu : B u) : L (fun k => u (k + 1)) = L u := by
  obtain ⟨C, hC⟩ := hu
  have key : ∀ j : ℕ, ∑ k ∈ Finset.range j, u ((k : ℤ) + 1) - ∑ k ∈ Finset.range j, u k
      = u j - u 0 := by
    intro j
    induction j with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; push_cast; linarith
  refine L_eq_of_tendsto ⟨C, fun k => hC _⟩ ⟨C, hC⟩ ?_
  refine squeeze_zero_norm (fun j => ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * C))
  rw [avg, avg, ← sub_div, key, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have h1 := abs_le.1 (hC j)
  have h2 := abs_le.1 (hC 0)
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Nat.cast_nonneg j)

lemma L_shift {u : ℤ → ℝ} (hu : B u) (i : ℤ) : L (fun k => u (k + i)) = L u := by
  obtain ⟨C, hC⟩ := hu
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := L_shift1 (u := fun k => u (k + i)) ⟨C, fun k => hC _⟩
    rw [← ih, ← this]; congr 1; funext k; congr 1; ring
  | pred i ih =>
    have := L_shift1 (u := fun k => u (k + (-(i : ℤ) - 1))) ⟨C, fun k => hC _⟩
    rw [← ih, ← this]; congr 1; funext k; congr 1; ring

abbrev G := DihedralGroup 0

/-- `ZMod 0` is `ℤ`. -/
def toZ (k : ℤ) : ZMod 0 := k

/-- `ZMod 0` is `ℤ`. -/
def idx (k : ZMod 0) : ℤ := k

/-- The left-invariant mean on the infinite dihedral group. -/
noncomputable def lam (g : G → ℝ) : ℝ :=
  (L (fun k : ℤ => g (DihedralGroup.r (toZ k))) +
    L (fun k : ℤ => g (DihedralGroup.sr (toZ k)))) / 2

/-- The indicator of `{r k, sr k : k ≥ 0}`. -/
noncomputable def f : G → ℝ
  | DihedralGroup.r k => if 0 ≤ idx k then 1 else 0
  | DihedralGroup.sr k => if 0 ≤ idx k then 1 else 0

lemma B_r {g : G → ℝ} (hg : OMA.S_mo_86468.Bdd g) :
    B (fun k : ℤ => g (DihedralGroup.r (toZ k))) := by
  obtain ⟨C, hC⟩ := hg; exact ⟨C, fun k => hC _⟩

lemma B_sr {g : G → ℝ} (hg : OMA.S_mo_86468.Bdd g) :
    B (fun k : ℤ => g (DihedralGroup.sr (toZ k))) := by
  obtain ⟨C, hC⟩ := hg; exact ⟨C, fun k => hC _⟩

lemma lam_mean : OMA.S_mo_86468.IsMean lam := by
  refine ⟨fun g h hg hh => ?_, fun c g hg => ?_, fun g hg h0 => ?_, ?_⟩
  · have h1 := L_add (B_r hg) (B_r hh)
    have h2 := L_add (B_sr hg) (B_sr hh)
    simp only [lam]
    have e1 : (fun k : ℤ => (g + h) (DihedralGroup.r (toZ k))) =
        (fun k : ℤ => g (DihedralGroup.r (toZ k))) + fun k : ℤ => h (DihedralGroup.r (toZ k)) := rfl
    have e2 : (fun k : ℤ => (g + h) (DihedralGroup.sr (toZ k))) =
        (fun k : ℤ => g (DihedralGroup.sr (toZ k))) + fun k : ℤ => h (DihedralGroup.sr (toZ k)) := rfl
    rw [e1, e2, h1, h2]; ring
  · have h1 := L_smul c (B_r hg)
    have h2 := L_smul c (B_sr hg)
    simp only [lam]
    have e1 : (fun k : ℤ => (c • g) (DihedralGroup.r (toZ k))) =
        c • fun k : ℤ => g (DihedralGroup.r (toZ k)) := rfl
    have e2 : (fun k : ℤ => (c • g) (DihedralGroup.sr (toZ k))) =
        c • fun k : ℤ => g (DihedralGroup.sr (toZ k)) := rfl
    rw [e1, e2, h1, h2]; ring
  · have h1 := L_nonneg (B_r hg) (fun k => h0 _)
    have h2 := L_nonneg (B_sr hg) (fun k => h0 _)
    simp only [lam]; linarith
  · have h1 : L (fun k : ℤ => (1 : G → ℝ) (DihedralGroup.r (toZ k))) = 1 := L_one fun k => rfl
    have h2 : L (fun k : ℤ => (1 : G → ℝ) (DihedralGroup.sr (toZ k))) = 1 := L_one fun k => rfl
    simp only [lam]; rw [h1, h2]; norm_num

lemma lam_left : OMA.S_mo_86468.IsLeftInv lam := by
  intro a g hg
  cases a with
  | r i =>
    have h1 := L_shift (B_r hg) (idx i)
    have h2 := L_shift (B_sr hg) (-idx i)
    have e1 : (fun k : ℤ => g (DihedralGroup.r i * DihedralGroup.r (toZ k))) =
        fun k : ℤ => g (DihedralGroup.r (toZ (k + idx i))) := by
      funext k; rw [DihedralGroup.r_mul_r]; congr 2; exact add_comm (idx i) k
    have e2 : (fun k : ℤ => g (DihedralGroup.r i * DihedralGroup.sr (toZ k))) =
        fun k : ℤ => g (DihedralGroup.sr (toZ (k + -idx i))) := by
      funext k; rw [DihedralGroup.r_mul_sr]; congr 2
    simp only [lam]; rw [e1, e2, h1, h2]
  | sr i =>
    have h1 := L_shift (B_sr hg) (idx i)
    have h2 := L_shift (B_r hg) (-idx i)
    have e1 : (fun k : ℤ => g (DihedralGroup.sr i * DihedralGroup.r (toZ k))) =
        fun k : ℤ => g (DihedralGroup.sr (toZ (k + idx i))) := by
      funext k; rw [DihedralGroup.sr_mul_r]; congr 2; exact add_comm (idx i) k
    have e2 : (fun k : ℤ => g (DihedralGroup.sr i * DihedralGroup.sr (toZ k))) =
        fun k : ℤ => g (DihedralGroup.r (toZ (k + -idx i))) := by
      funext k; rw [DihedralGroup.sr_mul_sr]; congr 2
    simp only [lam]; rw [e1, e2, h1, h2]; ring

lemma f_bdd : OMA.S_mo_86468.Bdd f := by
  refine ⟨1, fun x => ?_⟩
  cases x <;> simp only [f] <;> split_ifs <;> norm_num

lemma lam_f : lam f = 1 := by
  have h1 : L (fun k : ℤ => f (DihedralGroup.r (toZ k))) = 1 :=
    L_one fun k => by simp [f, idx, toZ]
  have h2 : L (fun k : ℤ => f (DihedralGroup.sr (toZ k))) = 1 :=
    L_one fun k => by simp [f, idx, toZ]
  simp only [lam]; rw [h1, h2]; norm_num

lemma f_disj (x : G) : f x + f (x * DihedralGroup.sr (toZ (-1))) ≤ 1 := by
  cases x with
  | r k =>
    rw [DihedralGroup.r_mul_sr]
    have e : idx ((toZ (-1)) - k) = -1 - idx k := rfl
    simp only [f, e]; split_ifs <;> first | omega | norm_num
  | sr k =>
    rw [DihedralGroup.sr_mul_sr]
    have e : idx ((toZ (-1)) - k) = -1 - idx k := rfl
    simp only [f, e]; split_ifs <;> first | omega | norm_num

instance : Countable G := by
  let φ : G → ℤ × Bool := fun x => match x with
    | DihedralGroup.r k => (idx k, false)
    | DihedralGroup.sr k => (idx k, true)
  refine Function.Injective.countable (f := φ) ?_
  intro x y h
  cases x <;> cases y <;>
    simp only [φ, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true] at h <;>
    first | exact congrArg DihedralGroup.r h | exact congrArg DihedralGroup.sr h

end OMA.CE86468

open OMA.CE86468 OMA.S_mo_86468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86468.main) := by
  intro hmain
  obtain ⟨ρ, hρ, hρR, hmax⟩ := hmain G ⟨lam, lam_mean, lam_left⟩ f f_bdd lam lam_mean lam_left
  obtain ⟨hadd, hsmul, hpos, hone⟩ := hρ
  -- the point mass at the identity is a mean
  have hδ : IsMean (fun g : G → ℝ => g 1) :=
    ⟨fun g h _ _ => rfl, fun c g _ => rfl, fun g _ h0 => h0 1, rfl⟩
  have h1 := hmax _ hδ
  have e1 : Phi f lam (fun g : G → ℝ => g 1) = 1 := by
    simp only [Phi, one_mul]; exact lam_f
  have e2 : Phi f lam ρ = ρ f := by
    have : (fun y : G => ρ (fun x => f (x * y))) = (ρ f) • (1 : G → ℝ) := by
      funext y; simp [hρR y f f_bdd]
    simp only [Phi]; rw [this, lam_mean.2.1 _ _ ⟨1, fun x => by simp⟩, lam_mean.2.2.2, mul_one]
  rw [e1, e2] at h1
  -- a right-invariant mean gives `f` at most `1/2`
  set s : G := DihedralGroup.sr (toZ (-1)) with hs
  set f' : G → ℝ := fun x => f (x * s) with hf'
  have hf'b : Bdd f' := by
    obtain ⟨C, hC⟩ := f_bdd; exact ⟨C, fun x => hC _⟩
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x; cases x <;> simp only [f] <;> split_ifs <;> norm_num
  set h : G → ℝ := fun x => 1 - f x - f' x with hh
  have hhb : Bdd h := by
    refine ⟨1, fun x => ?_⟩
    have a1 := f_disj x
    have a2 := hf0 x
    have a3 := hf0 (x * s)
    simp only [hh, hf']; rw [abs_le]; constructor <;> linarith
  have hsum : (f + f') + h = 1 := by funext x; simp [hh]
  have hffb : Bdd (f + f') := by
    refine ⟨1, fun x => ?_⟩
    have a1 := f_disj x
    have a2 := hf0 x
    have a3 := hf0 (x * s)
    simp only [Pi.add_apply, hf']; rw [abs_le]; constructor <;> linarith
  have k1 := hadd (f + f') h hffb hhb
  have k2 := hadd f f' f_bdd hf'b
  have k3 : ρ f' = ρ f := hρR s f f_bdd
  have k4 : 0 ≤ ρ h := hpos h hhb (fun x => by have := f_disj x; simp only [hh, hf']; linarith)
  rw [hsum, hone] at k1
  linarith
