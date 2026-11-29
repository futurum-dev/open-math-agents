import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2

-- The multiplicative forest construction and domination induction are adapted from
-- PianothShaveck, reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1, commit 2196079b25.
namespace PrimeExpansionRecord

theorem half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1+p = 2*((1+p)/2) := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem forest_exists (terminal : ℕ+) (label : ℕ → ℕ+) : ∃ T : ℕ →* ℕ, T 2 = terminal ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = (label p : ℕ) * T (1+p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      label p * terminal *
        (((1+p)/2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else terminal
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t,ha]
      by_cases hb : b = 0
      · simp [t,hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t,hp.ne_zero,Nat.primeFactorsList_prime hp]
  have htwo : T 2 = terminal := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T,htwo,?_,?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t,hn]
  · intro p hp h
    have hh : (1+p)/2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = (label p : ℕ) * ((terminal : ℕ) * t ((1+p)/2))
    simp only [t,if_neg hh]
    exact Nat.mul_assoc _ _ _

theorem dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → f p = f (1+p)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega), half_eq hp (by omega), map_mul, h2]
      have := ih ((1+n)/2) (by omega)
      omega
    · obtain ⟨d,hd,hd2,hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d*(n/d) := he.symm
           _ ≤ f d * f (n/d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
           _ = f n := by rw [← map_mul, he]

theorem record (F : ℕ →* ℕ) (G : ℕ → ℕ →* ℕ)
    (f2 : F 2 = 2) (g2 : ∀ r, G r 2 = 1)
    (fs : ∀ p, p.Prime → 3 ≤ p → F p = F (1+p))
    (gs : ∀ r p, p.Prime → 3 ≤ p →
      G r p = (if p = r then 2 else 1) * G r (1+p))
    (n : ℕ) (hn : 0 < n) : ∃ (e : ℕ) (L : List ℕ),
      (∀ p ∈ L, Nat.Prime p ∧ 3 ≤ p) ∧ F n = 2^e ∧
      (∀ r, G r n = 2^(L.count r)) ∧
      n * (L.map (fun p => p+1)).prod = 2^e * L.prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · interval_cases n
      · exact ⟨0, [], by simp⟩
      · exact ⟨1, [], by simp [f2, g2]⟩
    by_cases hp : n.Prime
    · let m := (1+n)/2
      have hhalf : 1+n = 2*m := half_eq hp (by omega)
      obtain ⟨e,L,hL,hF,hG,hprod⟩ := ih m (by dsimp [m]; omega) (by omega)
      refine ⟨e+1, n::L, ?_, ?_, ?_, ?_⟩
      · simpa only [List.mem_cons, forall_eq_or_imp] using
          And.intro (And.intro hp (by omega : 3 ≤ n)) hL
      · rw [fs n hp (by omega), hhalf, map_mul, f2, hF, pow_succ']
      · intro r
        rw [gs r n hp (by omega), hhalf, map_mul, g2, one_mul, hG]
        by_cases h : n = r
        · subst r
          simp [pow_succ']
        · simp [h]
      · simp only [List.map_cons, List.prod_cons, pow_succ']
        calc
          _ = n * (2 * (m * (L.map (fun p => p+1)).prod)) := by rw [← mul_assoc 2, ← hhalf]; ring
          _ = _ := by rw [hprod]; ring
    · obtain ⟨a, ha, ha2, hal⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      let b := n/a
      have hmul : a*b=n := Nat.mul_div_cancel' ha
      have hb : b < n := Nat.div_lt_self hn ha2
      obtain ⟨i,L,hL,hF,hG,hprod⟩ := ih a hal (by omega)
      obtain ⟨j,K,hK,kF,kG,kprod⟩ := ih b hb (by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hmul; omega)
      refine ⟨i+j, L++K, ?_, ?_, ?_, ?_⟩
      · intro p hp
        exact (List.mem_append.mp hp).elim (hL p) (hK p)
      · rw [← hmul, map_mul, hF, kF, pow_add]
      · intro r
        rw [← hmul, map_mul, hG, kG, List.count_append, pow_add]
      · simp only [List.map_append, List.prod_append, ← hmul, pow_add]
        linear_combination b * (K.map (fun p => p+1)).prod * hprod + 2^i * L.prod * kprod

end PrimeExpansionRecord

open PrimeExpansionRecord in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2.H1 := by
  classical
  obtain ⟨F,f2,_,fstep⟩ := forest_exists 2 (fun _ => 1)
  have fs (p : ℕ) (hp : p.Prime) (h : 3 ≤ p) : F p = F (1+p) := by simpa using fstep p hp h
  have gexist (r : ℕ) := forest_exists 1 (fun p => if p = r then 2 else 1)
  choose G g2 gpos gstep using gexist
  have gs (r p : ℕ) (hp : p.Prime) (h : 3 ≤ p) :
      G r p = (if p = r then 2 else 1) * G r (1+p) := by
    split_ifs with he <;> simpa [he] using gstep r p hp h
  exact ⟨F, G, f2, dominates F f2 fs, fs, g2, fun r n h => Nat.pos_of_ne_zero (gpos r n h.ne'), gs,
    record F G f2 g2 fs gs⟩
