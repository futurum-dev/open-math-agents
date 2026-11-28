import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1
-- Credit: @futurum-dev

/-! Base 12 digits. The colouring 0 0 1 0 0 1 1 2 2 1 2 2 of the residues modulo 12 has no monochromatic
x, x + d, x + 2d with d nonzero modulo 12 (a finite check). Colour a natural number by the colours of
its k lowest base 12 digits. If a, a + t, a + 2t have the same colour, the lowest digits force 12 | t,
and then the quotients a / 12, a / 12 + t / 12, a / 12 + 2 (t / 12) have the same colour for k - 1. -/

namespace OMA142Digits

def tab : ℕ → Fin 3 := fun r =>
  if r = 2 ∨ r = 5 ∨ r = 6 ∨ r = 9 then 1 else if r = 7 ∨ r = 8 ∨ r = 10 ∨ r = 11 then 2 else 0

lemma tab_fin : ∀ x : Fin 12, ∀ d : Fin 12,
    tab x.val = tab ((x.val + d.val) % 12) → tab ((x.val + d.val) % 12)
      = tab ((x.val + 2 * d.val) % 12) → d.val = 0 := by
  decide

lemma tab_free (a t : ℕ) (h1 : tab (a % 12) = tab ((a + t) % 12))
    (h2 : tab ((a + t) % 12) = tab ((a + 2 * t) % 12)) : 12 ∣ t := by
  have e1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := by omega
  have e2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
  rw [e1] at h1 h2
  rw [e2] at h2
  have h := tab_fin ⟨a % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨t % 12, Nat.mod_lt _ (by norm_num)⟩ h1 h2
  exact Nat.dvd_of_mod_eq_zero h

theorem main : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ,
    c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => ⟨0, by norm_num⟩, fun a t _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hpow : 3 * 3 ^ k = 3 ^ (k + 1) := by ring
    refine ⟨fun a => Fin.cast hpow (finProdFinEquiv (tab (a % 12), c (a / 12))), ?_⟩
    intro a t h1 h2
    have i1 := finProdFinEquiv.injective (Fin.cast_injective hpow h1)
    have i2 := finProdFinEquiv.injective (Fin.cast_injective hpow h2)
    rw [Prod.mk.injEq] at i1 i2
    obtain ⟨s, rfl⟩ := tab_free a t i1.1 i2.1
    have d1 : (a + 12 * s) / 12 = a / 12 + s := by omega
    have d2 : (a + 2 * (12 * s)) / 12 = a / 12 + 2 * s := by omega
    have j1 := i1.2
    have j2 := i2.2
    rw [d1] at j1 j2
    rw [d2] at j2
    have := hc (a / 12) s j1 j2
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul_left 12 this

end OMA142Digits

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H1 :=
  OMA142Digits.main
