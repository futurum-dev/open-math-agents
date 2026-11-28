import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R2.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R2.H1.R2.H1.R1
-- Credit: @futurum-dev

/-!
The Gowers U^3 generalized von Neumann inequality on ZMod p for four linear forms x + c_i d.

Three Cauchy-Schwarz steps. One step (lemma step): substitute x to x - c d so that the bounded
function g no longer depends on d, apply Cauchy-Schwarz in x, expand the square with d' = d + h and
substitute back. This replaces every remaining function u(x + b d) by its multiplicative
derivative D ((b - c) h) u, with the same coefficient b. After removing f0, f1, f2 in turn only
the triple derivative of f3 is left, the sum over x and d is p times a plain sum, and the nonzero
factors c3 - c0, c3 - c1, c3 - c2 are removed by reindexing the three shifts.
Only c0, c1, c2 different from c3 is used.
-/

namespace OMA.GvN

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The multiplicative derivative of a function. -/
def D (t : ZMod p) (f : ZMod p → ℝ) : ZMod p → ℝ := fun y => f y * f (y + t)

lemma D_bdd {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (t : ZMod p) : ∀ x, |D t f x| ≤ 1 := by
  intro x
  unfold D
  rw [abs_mul]
  exact mul_le_one₀ (hf x) (abs_nonneg _) (hf _)

lemma sq_sum_le (a : ZMod p → ℝ) : (∑ h, a h) ^ 2 ≤ (p : ℝ) * ∑ h, a h ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := a)
  rwa [card_univ, ZMod.card] at h

lemma reidx (a : ZMod p) (ha : a ≠ 0) (G : ZMod p → ℝ) : ∑ h, G (a * h) = ∑ t, G t :=
  Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => by simp)

lemma lin (b : ZMod p) (w : ZMod p → ℝ) :
    ∑ x : ZMod p, ∑ d : ZMod p, w (x + b * d) = (p : ℝ) * ∑ y, w y := by
  rw [sum_comm]
  have h : ∀ d : ZMod p, ∑ x : ZMod p, w (x + b * d) = ∑ y, w y := fun d =>
    Fintype.sum_equiv (Equiv.addRight (b * d)) _ _ (fun _ => by simp)
  simp_rw [h]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

/-- One Cauchy-Schwarz step, removing a bounded function. -/
lemma step (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (c : ZMod p) (K : ZMod p → ZMod p → ℝ) :
    (∑ x, ∑ d, g (x + c * d) * K x d) ^ 2 ≤
      (p : ℝ) * ∑ h, ∑ x, ∑ d, K x d * K (x - c * h) (d + h) := by
  have e1 : ∑ x, ∑ d, g (x + c * d) * K x d = ∑ y, g y * ∑ d, K (y - c * d) d := by
    rw [sum_comm]
    simp_rw [mul_sum]
    rw [sum_comm (f := fun y d => g y * K (y - c * d) d)]
    refine sum_congr rfl fun d _ => ?_
    exact Fintype.sum_equiv (Equiv.addRight (c * d)) _ _ (fun x => by simp)
  have e2 : ∀ y, (∑ d, K (y - c * d) d) ^ 2 =
      ∑ d, ∑ h, K (y - c * d) d * K (y - c * d - c * h) (d + h) := by
    intro y
    rw [sq, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun h => ?_)).symm
    simp only [Equiv.coe_addLeft]
    rw [show y - c * d - c * h = y - c * (d + h) by ring]
  have e3 : ∑ y, ∑ d, ∑ h, K (y - c * d) d * K (y - c * d - c * h) (d + h) =
      ∑ h, ∑ x, ∑ d, K x d * K (x - c * h) (d + h) := by
    rw [sum_comm]
    have h : ∀ d, ∑ y, ∑ h, K (y - c * d) d * K (y - c * d - c * h) (d + h) =
        ∑ x, ∑ h, K x d * K (x - c * h) (d + h) := fun d =>
      Fintype.sum_equiv (Equiv.subRight (c * d)) _ _ (fun y => by simp)
    simp_rw [h]
    rw [sum_comm]
    refine (sum_congr rfl fun x _ => sum_comm).trans ?_
    exact sum_comm
  have hgs : ∑ y, g y ^ 2 ≤ (p : ℝ) := by
    calc ∑ y, g y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) :=
          sum_le_sum fun y _ => (sq_le_one_iff_abs_le_one _).mpr (hg y)
      _ = p := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rw [e1]
  calc (∑ y, g y * ∑ d, K (y - c * d) d) ^ 2
      ≤ (∑ y, g y ^ 2) * ∑ y, (∑ d, K (y - c * d) d) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (p : ℝ) * ∑ y, (∑ d, K (y - c * d) d) ^ 2 :=
        mul_le_mul_of_nonneg_right hgs (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by simp_rw [e2]; rw [e3]

lemma red3 (a b₁ b₂ b₃ : ZMod p) (g u₁ u₂ u₃ : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, ∑ d, g (x + a * d) * u₁ (x + b₁ * d) * u₂ (x + b₂ * d) * u₃ (x + b₃ * d)) ^ 2 ≤
      (p : ℝ) * ∑ h, ∑ x, ∑ d, D ((b₁ - a) * h) u₁ (x + b₁ * d) *
        D ((b₂ - a) * h) u₂ (x + b₂ * d) * D ((b₃ - a) * h) u₃ (x + b₃ * d) := by
  have h := step g hg a (fun x d => u₁ (x + b₁ * d) * u₂ (x + b₂ * d) * u₃ (x + b₃ * d))
  have ea : ∀ b x d h : ZMod p, x - a * h + b * (d + h) = x + b * d + (b - a) * h := by
    intros; ring
  simp only [ea] at h
  calc _ = (∑ x, ∑ d, g (x + a * d) * (u₁ (x + b₁ * d) * u₂ (x + b₂ * d) * u₃ (x + b₃ * d))) ^ 2 := by
        congr 1
        exact sum_congr rfl fun x _ => sum_congr rfl fun d _ => by ring
    _ ≤ _ := h
    _ = _ := by
        congr 1
        refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
        simp only [D]
        ring

lemma red2 (a b₁ b₂ : ZMod p) (g u₁ u₂ : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, ∑ d, g (x + a * d) * u₁ (x + b₁ * d) * u₂ (x + b₂ * d)) ^ 2 ≤
      (p : ℝ) * ∑ h, ∑ x, ∑ d, D ((b₁ - a) * h) u₁ (x + b₁ * d) *
        D ((b₂ - a) * h) u₂ (x + b₂ * d) := by
  have h := step g hg a (fun x d => u₁ (x + b₁ * d) * u₂ (x + b₂ * d))
  have ea : ∀ b x d h : ZMod p, x - a * h + b * (d + h) = x + b * d + (b - a) * h := by
    intros; ring
  simp only [ea] at h
  calc _ = (∑ x, ∑ d, g (x + a * d) * (u₁ (x + b₁ * d) * u₂ (x + b₂ * d))) ^ 2 := by
        congr 1
        exact sum_congr rfl fun x _ => sum_congr rfl fun d _ => by ring
    _ ≤ _ := h
    _ = _ := by
        congr 1
        refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
        simp only [D]
        ring

lemma red1 (a b : ZMod p) (g u : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, ∑ d, g (x + a * d) * u (x + b * d)) ^ 2 ≤
      (p : ℝ) * ∑ h, ∑ x, ∑ d, D ((b - a) * h) u (x + b * d) := by
  have h := step g hg a (fun x d => u (x + b * d))
  have ea : ∀ b x d h : ZMod p, x - a * h + b * (d + h) = x + b * d + (b - a) * h := by
    intros; ring
  simp only [ea] at h
  exact h

lemma comm4 (E : ZMod p → ZMod p → ZMod p → ZMod p → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ y, E a b c y = ∑ y, ∑ a, ∑ b, ∑ c, E a b c y := by
  calc ∑ a, ∑ b, ∑ c, ∑ y, E a b c y = ∑ a, ∑ b, ∑ y, ∑ c, E a b c y :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a, ∑ y, ∑ b, ∑ c, E a b c y := sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

lemma reidx3 (a₁ a₂ a₃ : ZMod p) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0)
    (Φ : ZMod p → ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ y, ∑ z, Φ (a₁ * x) (a₂ * y) (a₃ * z) = ∑ x, ∑ y, ∑ z, Φ x y z := by
  calc ∑ x, ∑ y, ∑ z, Φ (a₁ * x) (a₂ * y) (a₃ * z)
      = ∑ x, ∑ y, ∑ z, Φ x (a₂ * y) (a₃ * z) :=
        reidx a₁ h₁ (fun x => ∑ y, ∑ z, Φ x (a₂ * y) (a₃ * z))
    _ = ∑ x, ∑ y, ∑ z, Φ x y (a₃ * z) :=
        sum_congr rfl fun x _ => reidx a₂ h₂ (fun y => ∑ z, Φ x y (a₃ * z))
    _ = _ := sum_congr rfl fun x _ => sum_congr rfl fun y _ => reidx a₃ h₃ (fun z => Φ x y z)

theorem gvn (c₀ c₁ c₂ c₃ : ZMod p) (h03 : c₀ ≠ c₃) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ) (b0 : ∀ x, |f₀ x| ≤ 1) (b1 : ∀ x, |f₁ x| ≤ 1)
    (b2 : ∀ x, |f₂ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
        f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
        f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hA := red3 c₀ c₁ c₂ c₃ f₀ f₁ f₂ f₃ b0
  have hB1 := fun h₁ : ZMod p => red2 c₁ c₂ c₃ (D ((c₁ - c₀) * h₁) f₁)
    (D ((c₂ - c₀) * h₁) f₂) (D ((c₃ - c₀) * h₁) f₃) (D_bdd b1 _)
  have hB2 := fun h₁ h₂ : ZMod p => red1 c₂ c₃ (D ((c₂ - c₁) * h₂) (D ((c₂ - c₀) * h₁) f₂))
    (D ((c₃ - c₁) * h₂) (D ((c₃ - c₀) * h₁) f₃)) (D_bdd (D_bdd b2 _) _)
  set A := ∑ x : ZMod p, ∑ d : ZMod p,
        f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d) with hAdef
  have k1 : A ^ 4 ≤ (p : ℝ) ^ 4 * ∑ h₁, ∑ h₂, ∑ x, ∑ d,
      D ((c₂ - c₁) * h₂) (D ((c₂ - c₀) * h₁) f₂) (x + c₂ * d) *
        D ((c₃ - c₁) * h₂) (D ((c₃ - c₀) * h₁) f₃) (x + c₃ * d) := by
    calc A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * _) ^ 2 := pow_le_pow_left₀ (sq_nonneg A) hA 2
      _ = (p : ℝ) ^ 2 * (_) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h₁, (_) ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_sum_le _) (by positivity)
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h₁, ((p : ℝ) * _)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun h₁ _ => hB1 h₁) hp0) (by positivity)
      _ = _ := by rw [← mul_sum]; ring
  have k2 : A ^ 8 ≤ (p : ℝ) ^ 11 * ∑ h₁, ∑ h₂, ∑ h₃, ∑ x, ∑ d,
      D ((c₃ - c₂) * h₃) (D ((c₃ - c₁) * h₂) (D ((c₃ - c₀) * h₁) f₃)) (x + c₃ * d) := by
    calc A ^ 8 = (A ^ 4) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 4 * _) ^ 2 := pow_le_pow_left₀ (by positivity) k1 2
      _ = (p : ℝ) ^ 8 * (_) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) * ∑ h₁, (_) ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_sum_le _) (by positivity)
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) * ∑ h₁, ((p : ℝ) * ∑ h₂, (_) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun h₁ _ => sq_sum_le _) hp0) (by positivity)
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) * ∑ h₁, ((p : ℝ) * ∑ h₂, ((p : ℝ) * _))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun h₁ _ => mul_le_mul_of_nonneg_left
              (sum_le_sum fun h₂ _ => hB2 h₁ h₂) hp0) hp0) (by positivity)
      _ = _ := by simp_rw [← mul_sum]; ring
  refine k2.trans (le_of_eq ?_)
  simp_rw [lin, ← mul_sum]
  rw [comm4, ← mul_assoc, ← pow_succ]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [reidx3 (c₃ - c₀) (c₃ - c₁) (c₃ - c₂) (sub_ne_zero.mpr h03.symm) (sub_ne_zero.mpr h13.symm)
    (sub_ne_zero.mpr h23.symm) (fun t₁ t₂ t₃ => D t₃ (D t₂ (D t₁ f₃)) y)]
  refine sum_congr rfl fun t₁ _ => sum_congr rfl fun t₂ _ => sum_congr rfl fun t₃ _ => ?_
  simp only [D]
  rw [show y + t₂ + t₁ = y + t₁ + t₂ by ring, show y + t₃ + t₁ = y + t₁ + t₃ by ring,
    show y + t₃ + t₂ = y + t₂ + t₃ by ring, show y + t₂ + t₃ + t₁ = y + t₁ + t₂ + t₃ by ring]
  ring

end OMA.GvN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R2_H1_R1.H1 := by
  intro p _ c₀ c₁ c₂ c₃ _ _ h03 _ h13 h23 f₀ f₁ f₂ f₃ b0 b1 b2
  exact OMA.GvN.gvn c₀ c₁ c₂ c₃ h03 h13 h23 f₀ f₁ f₂ f₃ b0 b1 b2
