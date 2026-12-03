import OMAStatements.S_mo_273710
import Mathlib

/-!
Disproof of the statement in PR #136693 (another account): for a real symmetric operator `S` that
is bounded on every `ℓ^p`, the spectrum on `ℓ^p`, `p ≠ 2`, need not be real.

Counterexample: the adjacency operator of the infinite binary tree on `ℕ` (the children of `n`
are `2n+1` and `2n+2`), `(S g)(n) = g(2n+1) + g(2n+2) + g(parent n)`. It is given by a symmetric
0/1 matrix with at most three ones in each row and column, so it maps each `ℓ^p` to itself, is
bounded there (closed graph theorem), is symmetric for the bilinear pairing and commutes with
conjugation. On `ℓ^∞` the bounded function `n ↦ 2 iᵈ + (-i/2)ᵈ`, `d` the depth of `n`, is an
eigenvector with eigenvalue `i`. So `i` lies in the spectrum of `S` on `ℓ^∞`.
-/

open scoped ENNReal
open Filter

namespace OMA.CE273710

/-- The adjacency operator of the binary tree on `ℕ` (children of `n` are `2n+1`, `2n+2`). -/
def raw (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  g (2 * n + 1) + g (2 * n + 2) + (if n = 0 then 0 else g ((n - 1) / 2))

lemma inj1 : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by
  simp only at h
  omega

lemma inj2 : Function.Injective (fun n : ℕ => 2 * n + 2) := fun a b h => by
  simp only at h
  omega

lemma memℓp_comp {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) (c : ℕ → ℕ)
    (hc : Function.Injective c) : Memℓp (fun n => f (c n)) p := by
  rcases eq_or_ne p ∞ with rfl | hne
  · rw [memℓp_infty_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨c n, rfl⟩⟩
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos (by intro h0; rw [h0] at hp; simp at hp) hne
    rw [memℓp_gen_iff hpos] at hf ⊢
    exact hf.comp_injective hc

lemma memℓp_par {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) :
    Memℓp (fun n => if n = 0 then 0 else f ((n - 1) / 2)) p := by
  rcases eq_or_ne p ∞ with rfl | hne
  · rw [memℓp_infty_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, if_false]
      exact le_trans (hC ⟨(n - 1) / 2, rfl⟩) (le_max_left _ _)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos (by intro h0; rw [h0] at hp; simp at hp) hne
    rw [memℓp_gen_iff hpos] at hf ⊢
    rw [← summable_nat_add_iff 1]
    apply Summable.even_add_odd
    · refine hf.congr fun k => ?_
      have e : (2 * k + 1 - 1) / 2 = k := by omega
      simp [e]
    · refine hf.congr fun k => ?_
      have e : (2 * k + 1) / 2 = k := by omega
      simp [e]

lemma memℓp_raw {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) : Memℓp (raw f) p :=
  ((memℓp_comp hp hf _ inj1).add (memℓp_comp hp hf _ inj2)).add (memℓp_par hp hf)

lemma raw_add (f g : ℕ → ℂ) : raw (f + g) = raw f + raw g := by
  funext n
  simp only [raw, Pi.add_apply]
  split_ifs <;> ring

lemma raw_smul (c : ℂ) (f : ℕ → ℂ) : raw (c • f) = c • raw f := by
  funext n
  simp only [raw, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The operator on `ℓ^p`, as a linear map. -/
noncomputable def Tlin (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →ₗ[ℂ] lp (fun _ : ℕ => ℂ) p where
  toFun f := ⟨raw f, memℓp_raw hp.out (lp.memℓp f)⟩
  map_add' f g := by
    apply Subtype.ext
    show raw (⇑(f + g)) = raw ⇑f + raw ⇑g
    rw [lp.coeFn_add, raw_add]
  map_smul' c f := by
    apply Subtype.ext
    show raw (⇑(c • f)) = c • raw ⇑f
    rw [lp.coeFn_smul, raw_smul]

lemma Tlin_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) (n : ℕ) :
    Tlin p f n = raw f n := rfl

lemma Tlin_cont (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (Tlin p) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hy
  have hcoe : ∀ n : ℕ, Continuous fun f : lp (fun _ : ℕ => ℂ) p => f n := fun n =>
    (continuous_apply n).comp lp.uniformContinuous_coe.continuous
  ext n
  have h1 : Tendsto (fun k => Tlin p (u k) n) atTop (nhds (y n)) :=
    ((hcoe n).tendsto y).comp hy
  have h2 : Tendsto (fun k => Tlin p (u k) n) atTop (nhds (Tlin p x n)) := by
    simp only [Tlin_apply, raw]
    have t1 := ((hcoe (2 * n + 1)).tendsto x).comp hu
    have t2 := ((hcoe (2 * n + 2)).tendsto x).comp hu
    have t3 := ((hcoe ((n - 1) / 2)).tendsto x).comp hu
    by_cases hn : n = 0
    · simp only [hn, if_true, add_zero]
      subst hn
      exact t1.add t2
    · simp only [hn, if_false]
      exact (t1.add t2).add t3
  exact tendsto_nhds_unique h1 h2

/-- The operator on `ℓ^p`. -/
noncomputable def TT (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  ⟨Tlin p, Tlin_cont p⟩

lemma TT_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) (n : ℕ) :
    TT p f n = raw f n := rfl

lemma holder_summable {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    {f g : ℕ → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) : Summable fun n => f n * g n := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0] at hp
    simp at hp
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hfs : Summable fun n => ‖f n‖ ^ p.toReal := (memℓp_gen_iff hP).1 hf
  by_cases hq : q = ∞
  · subst hq
    have hp1 : p = 1 := by simpa using hpq
    subst hp1
    rw [memℓp_infty_iff] at hg
    obtain ⟨C, hC⟩ := hg
    have hf' : Summable fun n => ‖f n‖ := by simpa using hfs
    refine Summable.of_norm_bounded (g := fun n => ‖f n‖ * C) (hf'.mul_right C) fun n => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg _)
  · have hq0 : q ≠ 0 := by
      intro h0
      rw [h0] at hpq
      simp at hpq
    have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hgs : Summable fun n => ‖g n‖ ^ q.toReal := (memℓp_gen_iff hQ).1 hg
    have hconj : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
      have h1 := congrArg ENNReal.toReal hpq
      rw [ENNReal.toReal_add (by simpa using hp0) (by simpa using hq0), ENNReal.toReal_inv,
        ENNReal.toReal_inv] at h1
      simpa using h1
    have hq' : 0 < q.toReal⁻¹ := inv_pos.2 hQ
    have hp1 : 1 < p.toReal := by
      have h2 : p.toReal⁻¹ < 1 := by linarith
      exact (inv_lt_one₀ hP).1 h2
    have hH : p.toReal.HolderConjugate q.toReal := Real.holderConjugate_iff.2 ⟨hp1, hconj⟩
    refine Summable.of_norm_bounded
      (g := fun n => ‖f n‖ ^ p.toReal / p.toReal + ‖g n‖ ^ q.toReal / q.toReal)
      ((hfs.div_const _).add (hgs.div_const _)) fun n => ?_
    rw [norm_mul]
    exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hH

/-- The summand of the parent term. -/
def parTerm (F G : ℕ → ℂ) (n : ℕ) : ℂ := (if n = 0 then 0 else F ((n - 1) / 2)) * G n

/-- The shifted summand. -/
def shTerm (F G : ℕ → ℂ) (m : ℕ) : ℂ := F (m / 2) * G (m + 1)

lemma parTerm_succ (F G : ℕ → ℂ) (m : ℕ) : parTerm F G (m + 1) = shTerm F G m := by
  unfold parTerm shTerm
  rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]

lemma shTerm_even (F G : ℕ → ℂ) :
    (fun k => shTerm F G (2 * k)) = fun k => F k * G (2 * k + 1) := by
  funext k
  unfold shTerm
  rw [Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]

lemma shTerm_odd (F G : ℕ → ℂ) :
    (fun k => shTerm F G (2 * k + 1)) = fun k => F k * G (2 * k + 2) := by
  funext k
  unfold shTerm
  have e : (2 * k + 1) / 2 = k := by omega
  rw [e]

lemma tsum_par (F G : ℕ → ℂ) (h1 : Summable fun k => F k * G (2 * k + 1))
    (h2 : Summable fun k => F k * G (2 * k + 2)) :
    Summable (parTerm F G) ∧
      ∑' n, parTerm F G n = ∑' k, F k * G (2 * k + 1) + ∑' k, F k * G (2 * k + 2) := by
  have hse : Summable fun k => shTerm F G (2 * k) := by
    rw [shTerm_even]
    exact h1
  have hso : Summable fun k => shTerm F G (2 * k + 1) := by
    rw [shTerm_odd]
    exact h2
  have hsv : Summable (shTerm F G) := Summable.even_add_odd hse hso
  have hsw1 : Summable fun m => parTerm F G (m + 1) := by
    have e : (fun m => parTerm F G (m + 1)) = shTerm F G := funext (parTerm_succ F G)
    rw [e]
    exact hsv
  have hs : Summable (parTerm F G) := (summable_nat_add_iff 1).1 hsw1
  refine ⟨hs, ?_⟩
  have hw0 : parTerm F G 0 = 0 := by
    unfold parTerm
    rw [if_pos rfl, zero_mul]
  calc ∑' n, parTerm F G n = parTerm F G 0 + ∑' m, parTerm F G (m + 1) := hs.tsum_eq_zero_add
    _ = ∑' m, shTerm F G m := by
        rw [hw0, zero_add]
        exact tsum_congr (parTerm_succ F G)
    _ = ∑' k, shTerm F G (2 * k) + ∑' k, shTerm F G (2 * k + 1) :=
        (tsum_even_add_odd hse hso).symm
    _ = ∑' k, F k * G (2 * k + 1) + ∑' k, F k * G (2 * k + 2) := by
        rw [shTerm_even, shTerm_odd]

/-- The radial eigenfunction profile. -/
noncomputable def phi (d : ℕ) : ℂ := 2 * Complex.I ^ d + (-Complex.I / 2) ^ d

lemma phi_norm (d : ℕ) : ‖phi d‖ ≤ 3 := by
  have h1 : ‖(2 : ℂ) * Complex.I ^ d‖ = 2 := by simp
  have h2 : ‖(-Complex.I / 2) ^ d‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by simp; norm_num)
  calc ‖phi d‖ ≤ ‖(2 : ℂ) * Complex.I ^ d‖ + ‖(-Complex.I / 2) ^ d‖ := norm_add_le _ _
    _ ≤ 3 := by linarith

/-- The eigenfunction: `phi` of the depth of the vertex. -/
noncomputable def ev : ℕ → ℂ := fun n => phi (Nat.log 2 (n + 1))

lemma ev_mem : Memℓp ev ∞ :=
  memℓp_infty_iff.2 ⟨3, by rintro _ ⟨n, rfl⟩; exact phi_norm _⟩

lemma log1 (n : ℕ) : Nat.log 2 (2 * n + 1 + 1) = Nat.log 2 (n + 1) + 1 := by
  rw [show 2 * n + 1 + 1 = (n + 1) * 2 by ring]
  exact Nat.log_mul_base (by norm_num) (by omega)

lemma log2 (n : ℕ) : Nat.log 2 (2 * n + 2 + 1) = Nat.log 2 (n + 1) + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  have e : (2 * n + 2 + 1) / 2 = n + 1 := by omega
  rw [e]

lemma log3 (n : ℕ) (hn : n ≠ 0) : Nat.log 2 (n + 1) = Nat.log 2 ((n - 1) / 2 + 1) + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  have e : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  rw [e]

lemma raw_ev (n : ℕ) : raw ev n = Complex.I * ev n := by
  unfold raw ev
  rw [log1, log2]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    simp only [zero_add, Nat.log_one_right, phi, pow_zero, pow_one]
    ring
  · rw [if_neg hn, log3 n hn]
    simp only [phi, pow_succ]
    linear_combination (2 * Complex.I ^ Nat.log 2 ((n - 1) / 2 + 1) +
      (-Complex.I / 2) ^ Nat.log 2 ((n - 1) / 2 + 1)) * Complex.I_sq

lemma I_mem : Complex.I ∈ spectrum ℂ (TT ∞) := by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have hv : (algebraMap ℂ (lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) Complex.I - TT ∞)
      (⟨ev, ev_mem⟩ : lp (fun _ : ℕ => ℂ) ∞) = 0 := by
    apply Subtype.ext
    funext n
    show Complex.I * ev n - raw ev n = 0
    rw [raw_ev]
    ring
  have h0 := congrArg (fun A : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞ =>
    A (⟨ev, ev_mem⟩ : lp (fun _ : ℕ => ℂ) ∞)) hb
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at h0
  rw [hv, map_zero] at h0
  have h1 : ev 0 = 0 := by
    have h2 := congrArg (fun v : lp (fun _ : ℕ => ℂ) ∞ => v 0) h0
    exact h2.symm
  have h3 : ev 0 = 3 := by
    simp only [ev, zero_add, Nat.log_one_right, phi, pow_zero]
    norm_num
  rw [h3] at h1
  norm_num at h1

end OMA.CE273710

open OMA.CE273710

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro h
  have key := h (TT ∞)
    (fun p hp f hf => memℓp_raw hp hf)
    (fun p _ => ⟨TT p, fun f g hfg n => by
      show raw f n = raw g n
      simp only [raw, hfg]⟩)
    (fun p q hp hpt hpq f g hf hg => by
      have hq1 : 1 ≤ q := by
        rw [← ENNReal.inv_le_one, ← hpq]
        exact le_add_self
      have a1 : Summable fun k => g k * f (2 * k + 1) := by
        have := holder_summable hp hpt hpq (memℓp_comp hp hf _ inj1) hg
        simpa [mul_comm] using this
      have a2 : Summable fun k => g k * f (2 * k + 2) := by
        have := holder_summable hp hpt hpq (memℓp_comp hp hf _ inj2) hg
        simpa [mul_comm] using this
      have b1 : Summable fun k => f k * g (2 * k + 1) :=
        holder_summable hp hpt hpq hf (memℓp_comp hq1 hg _ inj1)
      have b2 : Summable fun k => f k * g (2 * k + 2) :=
        holder_summable hp hpt hpq hf (memℓp_comp hq1 hg _ inj2)
      have eL : (fun n => raw f n * g n) = fun n => (g n * f (2 * n + 1) + g n * f (2 * n + 2)) +
          parTerm f g n := by
        funext n
        simp only [raw, parTerm]
        ring
      have eR : (fun n => f n * raw g n) = fun n => (f n * g (2 * n + 1) + f n * g (2 * n + 2)) +
          parTerm g f n := by
        funext n
        simp only [raw, parTerm]
        ring
      show ∑' n, raw f n * g n = ∑' n, f n * raw g n
      rw [eL, eR, (a1.add a2).tsum_add (tsum_par f g b1 b2).1, a1.tsum_add a2,
        (tsum_par f g b1 b2).2, (b1.add b2).tsum_add (tsum_par g f a1 a2).1, b1.tsum_add b2,
        (tsum_par g f a1 a2).2]
      ring)
    (fun f g hfg n => by
      show raw g n = (starRingEnd ℂ) (raw f n)
      simp only [raw, hfg, map_add]
      split_ifs <;> simp)
    ∞ (by simp) (TT ∞)
    (fun f g hfg n => by
      show raw f n = raw g n
      simp only [raw, hfg])
    Complex.I I_mem
  simp at key
