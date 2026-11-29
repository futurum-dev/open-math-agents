import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Call a base-p digit big when it is at least p/2; by Kummer every big digit of m gives a carry in m + m, so
v_p(C(2m, m)) is at least the number of big digits. Fix J with p^J >= 4k and split the digit positions
J, ..., J + J b - 1 into J blocks of length b. If p^J does not divide m and every block contains a big digit,
then v_p(C(2m, m)) >= J > v_p(m). The exceptional m (p^J | m, or some block has only small digits) are counted
by periodicity: a block of b small digits has density (s/p)^b with s < p small digits, and b is chosen with
4 k J s^b <= p^b, so the exceptional set has density at most 1/k in every long interval. -/

namespace OMA396DD

open Finset

/-- The base-`p` digit of `m` at position `q` is at least `p / 2`. -/
def big (p m q : ℕ) : Prop := p ≤ 2 * (m / p ^ q % p)

/-- No digit of `m` at the positions `c, ..., c + b - 1` is big. -/
def Pblk (p c b m : ℕ) : Prop := ∀ t < b, 2 * (m / p ^ (c + t) % p) < p

instance (p c b : ℕ) : DecidablePred (Pblk p c b) := fun m => by unfold Pblk; infer_instance

/-- Numbers below `p ^ b` all of whose `b` digits are small. -/
def AS (p b : ℕ) : Finset ℕ := (range (p ^ b)).filter (fun y => ∀ t < b, 2 * (y / p ^ t % p) < p)

lemma per_count (Q : ℕ) (hQ : 0 < Q) (P : ℕ → Prop) [DecidablePred P] (hper : Function.Periodic P Q) :
    ∀ n a : ℕ, ((Ico a (a + n)).filter P).card ≤ Q.count P * (n / Q + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rcases Nat.lt_or_ge n Q with h | h
    · calc ((Ico a (a + n)).filter P).card
          ≤ ((Ico a (a + Q)).filter P).card :=
            card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by omega)))
        _ = Q.count P := Nat.filter_Ico_card_eq_of_periodic a Q P hper
        _ ≤ Q.count P * (n / Q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    · have hsub : Ico a (a + n) ⊆ Ico a (a + Q) ∪ Ico (a + Q) (a + Q + (n - Q)) := by
        intro x hx
        simp only [mem_union, mem_Ico] at hx ⊢
        omega
      have h1 := card_le_card (filter_subset_filter P hsub)
      rw [filter_union] at h1
      have h2 := card_union_le ((Ico a (a + Q)).filter P) ((Ico (a + Q) (a + Q + (n - Q))).filter P)
      have h3 := Nat.filter_Ico_card_eq_of_periodic a Q P hper
      have h4 := ih (n - Q) (by omega) (a + Q)
      have h5 : n / Q = (n - Q) / Q + 1 := by
        rw [← Nat.add_div_right _ hQ]
        congr 1
        omega
      rw [h5]
      have h6 : Q.count P * ((n - Q) / Q + 1 + 1) = Q.count P * ((n - Q) / Q + 1) + Q.count P := by
        ring
      omega

lemma small_lt (p : ℕ) (hp : 2 ≤ p) : ((range p).filter (fun d => 2 * d < p)).card < p := by
  have h : (range p).filter (fun d => 2 * d < p) ⊂ range p :=
    filter_ssubset.mpr ⟨p - 1, mem_range.mpr (by omega), by omega⟩
  simpa using card_lt_card h

lemma AS_card (p : ℕ) (hp : 0 < p) :
    ∀ b : ℕ, (AS p b).card ≤ ((range p).filter (fun d => 2 * d < p)).card ^ b := by
  intro b
  induction b with
  | zero => simp [AS]
  | succ b ih =>
    calc (AS p (b + 1)).card ≤ (((range p).filter (fun d => 2 * d < p)) ×ˢ AS p b).card := by
          apply card_le_card_of_injOn (fun y => (y % p, y / p))
          · intro y hy
            rw [AS, mem_coe, mem_filter, mem_range] at hy
            obtain ⟨hy1, hy2⟩ := hy
            rw [mem_coe, mem_product, AS, mem_filter, mem_filter, mem_range, mem_range]
            refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, ?_, ?_⟩
            · have h0 := hy2 0 (by omega)
              simpa using h0
            · rw [pow_succ] at hy1
              exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy1)
            · intro t ht
              have h1 := hy2 (t + 1) (by omega)
              have e : y / p ^ (t + 1) = y / p / p ^ t := by
                rw [pow_succ, mul_comm, Nat.div_div_eq_div_mul]
              rw [e] at h1
              exact h1
          · intro y _ y' _ h
            simp only [Prod.mk.injEq] at h
            calc y = y % p + p * (y / p) := (Nat.mod_add_div y p).symm
              _ = y' % p + p * (y' / p) := by rw [h.1, h.2]
              _ = y' := Nat.mod_add_div y' p
      _ = ((range p).filter (fun d => 2 * d < p)).card * (AS p b).card := card_product _ _
      _ ≤ ((range p).filter (fun d => 2 * d < p)).card *
            ((range p).filter (fun d => 2 * d < p)).card ^ b := Nat.mul_le_mul_left _ ih
      _ = ((range p).filter (fun d => 2 * d < p)).card ^ (b + 1) := by ring

lemma Pblk_per (p c b : ℕ) (hp : 0 < p) : Function.Periodic (Pblk p c b) (p ^ (c + b)) := by
  intro m
  unfold Pblk
  refine propext (forall₂_congr (fun t ht => ?_))
  have e : p ^ (c + b) = p ^ (c + t) * (p * p ^ (b - t - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hp _), Nat.add_mul_mod_self_left]

lemma Pblk_count (p c b : ℕ) (hp : 0 < p) :
    (p ^ (c + b)).count (Pblk p c b) ≤ p ^ c * ((range p).filter (fun d => 2 * d < p)).card ^ b := by
  rw [Nat.count_eq_card_filter_range]
  calc ((range (p ^ (c + b))).filter (Pblk p c b)).card ≤ ((range (p ^ c)) ×ˢ AS p b).card := by
        apply card_le_card_of_injOn (fun x => (x % p ^ c, x / p ^ c))
        · intro x hx
          rw [mem_coe, mem_filter, mem_range] at hx
          obtain ⟨hx1, hx2⟩ := hx
          rw [mem_coe, mem_product, AS, mem_filter, mem_range, mem_range]
          refine ⟨Nat.mod_lt _ (pow_pos hp _),
            Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hx1), fun t ht => ?_⟩
          have h1 := hx2 t ht
          have e : x / p ^ (c + t) = x / p ^ c / p ^ t := by
            rw [pow_add, Nat.div_div_eq_div_mul]
          rw [e] at h1
          exact h1
        · intro y _ y' _ h
          simp only [Prod.mk.injEq] at h
          calc y = y % p ^ c + p ^ c * (y / p ^ c) := (Nat.mod_add_div y _).symm
            _ = y' % p ^ c + p ^ c * (y' / p ^ c) := by rw [h.1, h.2]
            _ = y' := Nat.mod_add_div y' _
    _ = p ^ c * (AS p b).card := by rw [card_product, card_range]
    _ ≤ p ^ c * ((range p).filter (fun d => 2 * d < p)).card ^ b :=
        Nat.mul_le_mul_left _ (AS_card p hp b)

lemma exists_b (s p c : ℕ) (h : s < p) : ∃ b : ℕ, c * s ^ b ≤ p ^ b := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨0, by simp⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hy : (s : ℝ) / p < 1 := by
    rw [div_lt_one hp]
    exact_mod_cast h
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / c by positivity) hy
  refine ⟨b, ?_⟩
  rw [div_pow, div_lt_div_iff₀ (by positivity) hcR] at hb
  have h2 : (c : ℝ) * (s : ℝ) ^ b ≤ (p : ℝ) ^ b := by nlinarith
  exact_mod_cast h2

/-- Outside a set of density at most `1/k` in every long interval, `m` is not divisible by `p ^ J`
and has `J` distinct big base-`p` digits. -/
theorem dens (p : ℕ) (hp : p.Prime) (k : ℕ) : ∃ J N : ℕ, ∀ a n : ℕ, N ≤ n →
    ∃ E : Finset ℕ, k * E.card ≤ n ∧ ∀ m ∈ Ico a (a + n), m ∉ E →
      ¬ p ^ J ∣ m ∧ ∃ Qs : Finset ℕ, Qs.card = J ∧ ∀ q ∈ Qs, big p m q := by
  classical
  have hp2 := hp.two_le
  have hp0 : 0 < p := hp.pos
  obtain ⟨sm, hsm⟩ : ∃ sm : ℕ, sm = ((range p).filter (fun d => 2 * d < p)).card := ⟨_, rfl⟩
  have hsmp : sm < p := by rw [hsm]; exact small_lt p hp2
  obtain ⟨J, hJ1, hJ⟩ : ∃ J : ℕ, 1 ≤ J ∧ 4 * k ≤ p ^ J :=
    ⟨4 * k + 1, by omega, by
      calc 4 * k ≤ 2 ^ (4 * k + 1) := by
            have := Nat.lt_two_pow_self (n := 4 * k + 1)
            omega
        _ ≤ p ^ (4 * k + 1) := Nat.pow_le_pow_left hp2 _⟩
  obtain ⟨b, hb⟩ := exists_b sm p (4 * k * J) hsmp
  refine ⟨J, 4 * k + 4 * k * J * p ^ (J + J * b + b), fun a n hn => ?_⟩
  refine ⟨(Ico a (a + n)).filter (fun m => p ^ J ∣ m ∨ ∃ i < J, Pblk p (J + i * b) b m), ?_, ?_⟩
  · have hsubE : (Ico a (a + n)).filter (fun m => p ^ J ∣ m ∨ ∃ i < J, Pblk p (J + i * b) b m)
        ⊆ (Ico a (a + n)).filter (fun m => p ^ J ∣ m) ∪
          (range J).biUnion (fun i => (Ico a (a + n)).filter (Pblk p (J + i * b) b)) := by
      intro m hm
      rw [mem_filter] at hm
      rcases hm.2 with h | ⟨i, hi, h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hm.1, h⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hm.1, h⟩⟩)
    have hc1 := (card_le_card hsubE).trans (card_union_le _ _)
    have hc2 : ((range J).biUnion (fun i => (Ico a (a + n)).filter (Pblk p (J + i * b) b))).card
        ≤ ∑ i ∈ range J, ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card := card_biUnion_le
    have hd : ((Ico a (a + n)).filter (fun m => p ^ J ∣ m)).card ≤ n / p ^ J + 1 := by
      have h := per_count (p ^ J) (pow_pos hp0 J) (fun m => p ^ J ∣ m)
        (fun m => propext Nat.dvd_add_self_right) n a
      have hcnt : (p ^ J).count (fun m => p ^ J ∣ m) ≤ 1 := by
        rw [Nat.count_eq_card_filter_range]
        apply card_le_one.mpr
        intro x hx y hy
        rw [mem_filter, mem_range] at hx hy
        rw [Nat.eq_zero_of_dvd_of_lt hx.2 hx.1, Nat.eq_zero_of_dvd_of_lt hy.2 hy.1]
      calc ((Ico a (a + n)).filter (fun m => p ^ J ∣ m)).card
          ≤ (p ^ J).count (fun m => p ^ J ∣ m) * (n / p ^ J + 1) := h
        _ ≤ 1 * (n / p ^ J + 1) := Nat.mul_le_mul_right _ hcnt
        _ = n / p ^ J + 1 := one_mul _
    have hblk : ∀ i ∈ range J, 4 * k * J * ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card
        ≤ n + 4 * k * J * p ^ (J + J * b + b) := by
      intro i hi
      have hi' := mem_range.mp hi
      have h := per_count (p ^ (J + i * b + b)) (pow_pos hp0 _) (Pblk p (J + i * b) b)
        (Pblk_per p (J + i * b) b hp0) n a
      have hcnt := Pblk_count p (J + i * b) b hp0
      rw [← hsm] at hcnt
      have hQ : p ^ (J + i * b + b) = p ^ (J + i * b) * p ^ b := pow_add _ _ _
      have h1 : ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card
          ≤ p ^ (J + i * b) * sm ^ b * (n / (p ^ (J + i * b) * p ^ b) + 1) := by
        rw [← hQ]
        exact h.trans (Nat.mul_le_mul_right _ hcnt)
      have h2 : 4 * k * J * (p ^ (J + i * b) * sm ^ b * (n / (p ^ (J + i * b) * p ^ b))) ≤ n := by
        calc 4 * k * J * (p ^ (J + i * b) * sm ^ b * (n / (p ^ (J + i * b) * p ^ b)))
            = p ^ (J + i * b) * (4 * k * J * sm ^ b) * (n / (p ^ (J + i * b) * p ^ b)) := by ring
          _ ≤ p ^ (J + i * b) * p ^ b * (n / (p ^ (J + i * b) * p ^ b)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
          _ ≤ n := Nat.mul_div_le n _
      have h3 : p ^ (J + i * b) * sm ^ b ≤ p ^ (J + J * b + b) := by
        calc p ^ (J + i * b) * sm ^ b ≤ p ^ (J + i * b) * p ^ b :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmp.le b)
          _ = p ^ (J + i * b + b) := (pow_add _ _ _).symm
          _ ≤ p ^ (J + J * b + b) := Nat.pow_le_pow_right hp0 (by
              have := Nat.mul_le_mul_right b hi'.le
              omega)
      calc 4 * k * J * ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card
          ≤ 4 * k * J * (p ^ (J + i * b) * sm ^ b * (n / (p ^ (J + i * b) * p ^ b) + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = 4 * k * J * (p ^ (J + i * b) * sm ^ b * (n / (p ^ (J + i * b) * p ^ b)))
            + 4 * k * J * (p ^ (J + i * b) * sm ^ b) := by ring
        _ ≤ n + 4 * k * J * p ^ (J + J * b + b) := Nat.add_le_add h2 (Nat.mul_le_mul_left _ h3)
    have hsum : 4 * k * J * (∑ i ∈ range J, ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card)
        ≤ J * (n + 4 * k * J * p ^ (J + J * b + b)) := by
      rw [mul_sum]
      calc ∑ i ∈ range J, 4 * k * J * ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card
          ≤ ∑ _i ∈ range J, (n + 4 * k * J * p ^ (J + J * b + b)) := sum_le_sum hblk
        _ = J * (n + 4 * k * J * p ^ (J + J * b + b)) := by simp
    have hsum' : 4 * k * (∑ i ∈ range J, ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card)
        ≤ n + 4 * k * J * p ^ (J + J * b + b) := by
      have h7 : J * (4 * k * (∑ i ∈ range J, ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card))
          ≤ J * (n + 4 * k * J * p ^ (J + J * b + b)) := by
        calc J * (4 * k * (∑ i ∈ range J, ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card))
            = 4 * k * J * (∑ i ∈ range J, ((Ico a (a + n)).filter (Pblk p (J + i * b) b)).card) := by
              ring
          _ ≤ J * (n + 4 * k * J * p ^ (J + J * b + b)) := hsum
      exact Nat.le_of_mul_le_mul_left h7 hJ1
    have hd' : 4 * k * (n / p ^ J + 1) ≤ n + 4 * k := by
      have h8 : 4 * k * (n / p ^ J) ≤ p ^ J * (n / p ^ J) := Nat.mul_le_mul_right _ hJ
      have h9 := Nat.mul_div_le n (p ^ J)
      linarith
    have a1 := Nat.mul_le_mul_left (4 * k) hc1
    have a2 := Nat.mul_le_mul_left (4 * k) hd
    have a3 := Nat.mul_le_mul_left (4 * k) hc2
    rw [Nat.mul_add] at a1
    linarith
  · intro m hm hmE
    have hnot : ¬ (p ^ J ∣ m ∨ ∃ i < J, Pblk p (J + i * b) b m) :=
      fun h => hmE (mem_filter.mpr ⟨hm, h⟩)
    rw [not_or] at hnot
    obtain ⟨hnd, hblk⟩ := hnot
    refine ⟨hnd, ?_⟩
    have hex : ∀ i, i < J → ∃ t, t < b ∧ big p m (J + i * b + t) := by
      intro i hi
      by_contra hcon
      apply hblk
      refine ⟨i, hi, fun t ht => ?_⟩
      by_contra h
      exact hcon ⟨t, ht, not_lt.mp h⟩
    choose! t ht using hex
    refine ⟨(range J).image (fun i => J + i * b + t i), ?_, ?_⟩
    · rw [card_image_of_injOn, card_range]
      intro i hi i' hi' h
      rw [mem_coe, mem_range] at hi hi'
      have h1 := (ht i hi).1
      have h2 := (ht i' hi').1
      have h' : J + i * b + t i = J + i' * b + t i' := h
      rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
      · have h3 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at h3
        omega
      · exact heq
      · have h3 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at h3
        omega
    · intro q hq
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      exact (ht i (mem_range.mp hi)).2

/-- Kummer: every big digit of `m` produces a carry in `m + m`. -/
lemma val_ge (p m : ℕ) (hp : p.Prime) (Qs : Finset ℕ) (hQ : ∀ q ∈ Qs, big p m q) :
    Qs.card ≤ m.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply card_le_card_of_injOn (· + 1)
  · intro q hq
    have hb : p ≤ 2 * (m / p ^ q % p) := hQ q (mem_coe.mp hq)
    have hcar : p ^ (q + 1) ≤ 2 * (m % p ^ (q + 1)) := by
      rw [Nat.mod_pow_succ, pow_succ]
      have h3 := Nat.mul_le_mul_left (p ^ q) hb
      nlinarith [Nat.zero_le (m % p ^ q)]
    have hlog : q + 1 ≤ Nat.log p (m + m) := Nat.le_log_of_pow_le hp.one_lt (by
      have := Nat.mod_le m (p ^ (q + 1))
      omega)
    beta_reduce
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
  · intro a _ b _ h
    have h' : a + 1 = b + 1 := h
    omega

end OMA396DD

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp k
  obtain ⟨J, N, h⟩ := OMA396DD.dens p hp k
  refine ⟨N, fun a n hn => ?_⟩
  obtain ⟨E, hE, hcov⟩ := h (a + 1) n hn
  refine ⟨E, hE, fun m hm hbad => ?_⟩
  by_contra hmE
  have hm1 := hm.1
  have hm2 := hm.2
  have hmI : m ∈ Finset.Ico (a + 1) (a + 1 + n) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨hnd, Qs, hcard, hQ⟩ := hcov m hmI hmE
  have hm0 : m ≠ 0 := by omega
  have h1 := OMA396DD.val_ge p m hp Qs hQ
  have h2 : m.factorization p < J := by
    by_contra hge
    exact hnd ((hp.pow_dvd_iff_le_factorization hm0).mpr (not_lt.mp hge))
  omega
