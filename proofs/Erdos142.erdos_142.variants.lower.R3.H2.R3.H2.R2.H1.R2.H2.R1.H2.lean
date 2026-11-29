import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H1.R2.H2.R1
-- Credit: @futurum-dev

/-! Digit colouring in base 12. The residues mod 12 are split into the classes {0,1,3,4}, {5,6,8,9},
{2,7,10,11}; no class contains x, x + u, x + 2u (mod 12) with u nonzero mod 12. Colour a by the classes of
its k lowest base 12 digits (a number below 3^k). If a, a + t, a + 2t get the same colour, the lowest
digit forces 12 | t, and then the higher digits of a / 12, a / 12 + t / 12, a / 12 + 2 (t / 12) agree,
so by induction 12^k | t. -/

namespace OMA142Digit

/-- The class of a residue mod 12. -/
def f (x : ℕ) : ℕ := [0, 0, 2, 0, 0, 1, 1, 2, 1, 1, 2, 2].getD x 0

lemma f_lt : ∀ x < 12, f x < 3 := by decide

lemma key : ∀ x < 12, ∀ u < 12,
    f x = f ((x + u) % 12) → f ((x + u) % 12) = f ((x + 2 * u) % 12) → u = 0 := by decide

/-- The colour: classes of the k lowest base 12 digits, in base 3. -/
def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => f (a % 12) + 3 * g k (a / 12)

lemma g_lt : ∀ k a : ℕ, g k a < 3 ^ k
  | 0, a => by simp [g]
  | k + 1, a => by
    have h1 := g_lt k (a / 12)
    have h2 := f_lt (a % 12) (Nat.mod_lt _ (by norm_num))
    have h3 : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    simp only [g]
    omega

lemma g_ap : ∀ k a t : ℕ, g k a = g k (a + t) → g k (a + t) = g k (a + 2 * t) → 12 ^ k ∣ t
  | 0, a, t => by intro _ _; simp
  | k + 1, a, t => by
    intro h1 h2
    simp only [g] at h1 h2
    have b0 := f_lt (a % 12) (Nat.mod_lt _ (by norm_num))
    have b1 := f_lt ((a + t) % 12) (Nat.mod_lt _ (by norm_num))
    have b2 := f_lt ((a + 2 * t) % 12) (Nat.mod_lt _ (by norm_num))
    have e1 : f (a % 12) = f ((a + t) % 12) := by omega
    have e2 : f ((a + t) % 12) = f ((a + 2 * t) % 12) := by omega
    have e3 : g k (a / 12) = g k ((a + t) / 12) := by omega
    have e4 : g k ((a + t) / 12) = g k ((a + 2 * t) / 12) := by omega
    have m1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := by omega
    have m2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
    rw [m1] at e1 e2
    rw [m2] at e2
    have hu := key (a % 12) (Nat.mod_lt _ (by norm_num)) (t % 12) (Nat.mod_lt _ (by norm_num)) e1 e2
    obtain ⟨t', rfl⟩ : ∃ t', t = 12 * t' := ⟨t / 12, by omega⟩
    have d1 : (a + 12 * t') / 12 = a / 12 + t' := by omega
    have d2 : (a + 2 * (12 * t')) / 12 = a / 12 + 2 * t' := by omega
    rw [d1] at e3 e4
    rw [d2] at e4
    have ih := g_ap k (a / 12) t' e3 e4
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 12 ih

end OMA142Digit

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R1.H2 := by
  intro k
  refine ⟨fun a => ⟨OMA142Digit.g k a, OMA142Digit.g_lt k a⟩, ?_⟩
  intro a t h1 h2
  exact OMA142Digit.g_ap k a t (congrArg Fin.val h1) (congrArg Fin.val h2)
