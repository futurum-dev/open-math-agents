import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2

/-!
# Fixed-core seed bounds via exponent structure and eventual primality

For an admissible exponent, every proper divisor with odd quotient is uniformly
bounded by H1. The only unbounded exponent families left are powers of two
and a bounded power of two times an odd prime. H2 and H3 ask for eventual
primality of the relevant Fermat number or alternating geometric quotient.

The converse characterization proves necessity of all three assertions.
It uses a uniform cap on the smooth divisors of the seed and the lower bound
q for every prime factor of the alternating quotient at prime index q.
Credit: @futurum-dev. The parent seed-divisibility lemma is due to @ubuwaits.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

-- Bound the exponents of all proper inherited shifts, independent of the odd index.
def H1 : Prop := ∀ c, (Odd c ∧ ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ∃ D, ∀ d k : ℕ,
  (∃ S : Finset ℕ,
      let b := 2^(d*k)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ (d*k) ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) → Odd k → 3 ≤ k → d ≤ D

-- Only finitely many composite Fermat numbers can occur as admissible seeds.
def H2 : Prop := ∀ c, (Odd c ∧ ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ∃ A : ℕ, ∀ t : ℕ,
  (∃ S : Finset ℕ,
      let b := 2^(2^t)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ (2^t) ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) → A < 2^t → (2^(2^t)+1).Prime

-- At each fixed base, the prime-index alternating geometric quotient is
-- eventually prime among admissible exponents. The cutoff may depend on the base.
def H3 : Prop := ∀ c, (Odd c ∧ ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ∀ t : ℕ, ∃ Q : ℕ, ∀ q : ℕ,
  q.Prime → Odd q → (∃ S : Finset ℕ,
      let b := 2^(2^t*q)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ (2^t*q) ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) → Q < q →
    ((2^(2^t*q)+1)/(2^(2^t)+1)).Prime

theorem pair_in_prime_product {p r x y : ℕ} (hp : p.Prime) (_hr : r.Prime)
    (hx : 0 < x) (hy : y.Prime) (hd : p*r ∣ x*y) : min p r ≤ x := by
  by_cases hpx : p ∣ x
  · exact (min_le_left _ _).trans (Nat.le_of_dvd hx hpx)
  have hpy := (hp.dvd_mul.mp ((dvd_mul_right p r).trans hd)).resolve_left hpx
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hy).mp hpy
  rw [Nat.mul_comm x p] at hd
  exact (min_le_right _ _).trans (Nat.le_of_dvd hx ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1 := by
  classical
  intro h1 h2 h3 c hco hc
  have hcore : (Odd c ∧ ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) := ⟨hco,hc⟩
  obtain ⟨D,hD⟩ := h1 c hcore
  obtain ⟨A,hA⟩ := h2 c hcore
  choose Q hQ using h3 c hcore
  let M := (Finset.range (D+1)).sup Q
  let L := max A (D*max (M+1) (D+1))
  refine ⟨2^L+1,?_⟩
  intro a S b u ha hcard hS hpr heq p r hp hr hpair
  have had : (∃ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) := ⟨S,ha,hcard,hS,hpr,heq⟩
  have small (h : a ≤ L) : min p r ≤ 2^L+1 :=
    (min_le_left p r).trans <| (Nat.le_of_dvd (by positivity)
      ((dvd_mul_right p r).trans hpair)).trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) 1)
  obtain ⟨t,m,hodd,ham⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a ≠ 0)
  by_cases hm : m = 1
  · have hat : a = 2^t := by simpa [hm] using ham
    by_cases h : a ≤ A
    · exact small (h.trans (le_max_left _ _))
    have hprime : (2^a+1).Prime := by
      simpa only [hat] using hA t (hat ▸ had) (by omega)
    have he := (Nat.prime_dvd_prime_iff_eq hp hprime).mp ((dvd_mul_right p r).trans hpair)
    have bad := Nat.le_of_dvd (by positivity : 0 < 2^a+1) hpair
    rw [← he] at bad
    nlinarith [hp.pos,hr.two_le]
  have hDL : D ≤ L :=
    (Nat.le_mul_of_pos_right D (lt_of_lt_of_le (Nat.succ_pos M) (le_max_left _ _))).trans (le_max_right _ _)
  by_cases hmPrime : m.Prime
  · have h3m : 3 ≤ m := by have := hmPrime.two_le; obtain ⟨j,hj⟩ := hodd; omega
    have had' : (∃ S : Finset ℕ,
      let b := 2^(2^t*m)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ (2^t*m) ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) := ham ▸ had
    have hd := hD (2^t) m had' hodd h3m
    have htD : t ≤ D := (Nat.lt_two_pow_self (n:=t)).le.trans hd
    have hmQ : Q t ≤ M := Finset.le_sup (s := Finset.range (D+1)) (f := Q) (by simp; omega)
    by_cases hsmall : m ≤ Q t
    · apply small
      rw [ham]
      exact (Nat.mul_le_mul hd ((hsmall.trans hmQ).trans
        ((Nat.le_succ _).trans (le_max_left _ _)))).trans (le_max_right _ _)
    have hprime := hQ t m hmPrime hodd had' (by omega)
    have hdiv : 2^(2^t)+1 ∣ 2^a+1 := by
      rw [ham,pow_mul 2 (2^t) m]
      simpa using hodd.nat_add_dvd_pow_add_pow (2^(2^t)) 1
    have hfac := Nat.mul_div_cancel' hdiv
    rw [← ham] at hprime
    rw [← hfac] at hpair
    have H := pair_in_prime_product hp hr (by positivity) hprime hpair
    exact H.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (hd.trans hDL)) 1)
  · let q := m.minFac
    let v := m / q
    let d := 2^t*v
    have hq := Nat.minFac_prime hm
    have hqo : Odd q := by
      apply hq.odd_of_ne_two
      intro hh
      have hh' : 2 ∣ m := hh ▸ Nat.minFac_dvd m
      exact hodd.not_two_dvd_nat hh'
    have hv : v*q=m := Nat.div_mul_cancel (Nat.minFac_dvd m)
    have hadq : a=d*q := by dsimp [d]; rw [Nat.mul_assoc,hv,ham]
    have hd := hD d q (hadq ▸ had) hqo (by have := hq.two_le; obtain ⟨i,hi⟩ := hqo; omega)
    have hqv : q ≤ v := Nat.minFac_le_div hodd.pos hmPrime
    have hvd : v ≤ d := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)
    apply small
    rw [hadq]
    exact (Nat.mul_le_mul hd ((hqv.trans (hvd.trans hd)).trans
      ((Nat.le_succ _).trans (le_max_right _ _)))).trans (le_max_right _ _)


theorem large_factor {a c B x : ℕ} (hc : (Odd c ∧ ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)) (had : (∃ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)))
    (hx : x ∣ 2^a+1) (hbig : (c * ∏ p ∈ Finset.Icc 1 B, p) < x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ B < p := by
  classical
  obtain ⟨S,ha,_,_,hS,hbal⟩ := had
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (by omega : 0<a) hc.1 S hbal
  have hdiv := hx.trans ((dvd_mul_right _ _).trans hseed)
  by_contra! h
  let T := S.filter (fun p => p ≤ B)
  let U := S.filter (fun p => ¬p ≤ B)
  have hp : (∏ p ∈ T, p)*(∏ p ∈ U, p) = ∏ p ∈ S, p :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ B) (fun p => p)
  rw [← hp, ← Nat.mul_assoc] at hdiv
  have hcop : x.Coprime (∏ p ∈ U, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hp
    have hpr := (hS p hs).1
    exact (hpr.coprime_iff_not_dvd.mpr (fun hd => hb (h p hpr hd))).symm
  have hsource := hcop.dvd_of_dvd_mul_right hdiv
  have hsub : T ⊆ Finset.Icc 1 B := by
    intro p hp
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(hS p hs).1.pos,hb⟩
  have hd := hsource.trans (Nat.mul_dvd_mul_left c (Finset.prod_dvd_prod_of_subset T
    (Finset.Icc 1 B) (fun p : ℕ => p) hsub))
  have hpos : 0 < (c * ∏ p ∈ Finset.Icc 1 B, p) := Nat.mul_pos hc.1.pos
    (Finset.prod_pos fun p hp => (Finset.mem_Icc.mp hp).1)
  exact (Nat.not_le_of_gt hbig) (Nat.le_of_dvd hpos hd)

theorem quotient_large {x k : ℕ} (hx : 2 ≤ x) (hk : 3 ≤ k) (ho : Odd k) :
    x+1 ≤ (x^k+1)/(x+1) := by
  have hdiv : x+1 ∣ x^k+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have he := Nat.mul_div_cancel' hdiv
  have h3 : (x+1)*(x+1) ≤ x^3+1 := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hx
    rw [hw]
    ring_nf
    omega
  have hh := h3.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hk) 1)
  rw [← he] at hh
  exact le_of_mul_le_mul_left hh (by omega : 0<x+1)

theorem inherited_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1) : H1 := by
  intro c hc
  obtain ⟨B,hB⟩ := h c hc.1 hc.2
  refine ⟨(c * ∏ p ∈ Finset.Icc 1 B, p),?_⟩
  intro d k had ho hk
  by_contra! hd
  let x := 2^d
  have hd0 : d ≠ 0 := by omega
  have hx : 2 ≤ x := Nat.le_self_pow hd0 2
  have hlarge : (c * ∏ p ∈ Finset.Icc 1 B, p) < x+1 := by have := Nat.lt_two_pow_self (n:=d); dsimp [x]; omega
  have hdiv : x+1 ∣ 2^(d*k)+1 := by
    rw [pow_mul]
    simpa [x] using ho.nat_add_dvd_pow_add_pow x 1
  let z := (2^(d*k)+1)/(x+1)
  have he : (x+1)*z = 2^(d*k)+1 := Nat.mul_div_cancel' hdiv
  have hz : x+1 ≤ z := by simpa [z,x,pow_mul] using quotient_large hx hk ho
  obtain ⟨p,hp,hpx,hpb⟩ := large_factor hc had hdiv hlarge
  obtain ⟨r,hr,hrz,hrb⟩ := large_factor hc had (he ▸ dvd_mul_left z (x+1)) (hlarge.trans_le hz)
  obtain ⟨S,ha,hcard,hsub,hS,hbal⟩ := had
  have hpair : p*r ∣ 2^(d*k)+1 := he ▸ Nat.mul_dvd_mul hpx hrz
  have hh := hB (d*k) S ha hcard hsub hS hbal p r hp hr hpair
  omega

theorem composite_pair {z : ℕ} (hz : 2 ≤ z) (hn : ¬z.Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p*r ∣ z := by
  obtain ⟨x,y,hx,hy,hxy⟩ := (Nat.not_prime_iff_exists_mul_eq hz).mp hn
  have hx1 : x ≠ 1 := by rintro rfl; simp at hxy; omega
  have hy1 : y ≠ 1 := by rintro rfl; simp at hxy; omega
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx1
  obtain ⟨r,hr,hry⟩ := Nat.exists_prime_and_dvd hy1
  exact ⟨p,r,hp,hr,hxy ▸ Nat.mul_dvd_mul hpx hry⟩

theorem fermat_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1) : H2 := by
  intro c hc
  obtain ⟨B,hB⟩ := h c hc.1 hc.2
  refine ⟨B,?_⟩
  intro t had ht
  obtain ⟨S,ha,hcard,hsub,hS,hbal⟩ := had
  by_contra hn
  have hpos := Nat.two_pow_pos (2^t)
  obtain ⟨p,r,hp,hr,hpr⟩ := composite_pair (by omega : 2 ≤ 2^(2^t)+1) hn
  have large (z : ℕ) (hz : z.Prime) (hd : z ∣ 2^(2^t)+1) : 2^t < z := by
    have hz2 := (even_two.pow_of_ne_zero (by positivity : (2:ℕ)^t≠0)).add_one.ne_two_of_dvd_nat hd
    obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hz hz2 hd
    have hjp : j ≠ 0 := by rintro rfl; simp at hj; exact hz.ne_one hj
    have hle := Nat.le_mul_of_pos_left (2^(t+1)) (Nat.pos_of_ne_zero hjp)
    rw [pow_succ] at hj hle
    omega
  have hpb := large p hp ((dvd_mul_right p r).trans hpr)
  have hrb := large r hr ((dvd_mul_left r p).trans hpr)
  have H := hB (2^t) S ha hcard hsub hS hbal p r hp hr hpr
  omega

theorem index_le_factor {x q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime)
    (hd : p ∣ (x^q+1)/(x+1)) : q ≤ p := by
  let z := (x^q+1)/(x+1)
  have hdiv : x+1 ∣ x^q+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have he : (x+1)*z = x^q+1 := Nat.mul_div_cancel' hdiv
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let y : ZMod p := -(x : ZMod p)
  have hy : y^q = 1 := by
    have hh : ((x : ZMod p)+1)*(z : ZMod p) = (x : ZMod p)^q+1 := by
      simpa using congrArg (fun n : ℕ => (n:ZMod p)) he
    rw [hcast,mul_zero] at hh
    dsimp [y]
    rw [ho.neg_pow]
    linear_combination hh
  by_cases hy1 : y = 1
  · have hgeom := geom_sum_mul (-(x:ℤ)) q
    rw [ho.neg_pow] at hgeom
    have he' : ((x:ℤ)+1)*(z:ℤ) = (x:ℤ)^q+1 := by exact_mod_cast he
    have heq : ((∑ i ∈ Finset.range q, (-(x:ℤ))^i) - (z:ℤ))*((x:ℤ)+1) = 0 := by
      linear_combination -hgeom - he'
    have hsum : (∑ i ∈ Finset.range q, (-(x:ℤ))^i) = (z:ℤ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by positivity))
    have hsum' := congrArg (Int.castRingHom (ZMod p)) hsum
    simp only [map_sum,map_pow,map_neg,Int.coe_castRingHom,Int.cast_natCast] at hsum'
    change (∑ i ∈ Finset.range q, y^i) = (z:ZMod p) at hsum'
    rw [hy1,hcast] at hsum'
    have hdq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp (by simpa using hsum')
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdq).symm.le
  · have horder : orderOf y = q := orderOf_eq_prime hy hy1
    have hy0 : y ≠ 0 := by rintro hz; simp [hz,zero_pow hq.ne_zero] at hy
    have hh := ZMod.orderOf_dvd_card_sub_one hy0
    rw [horder] at hh
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hh
    omega

theorem quotient_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1) : H3 := by
  intro c hc t
  let d := 2^t
  change ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Odd q → (∃ S : Finset ℕ,
      let b := 2^(d*q)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ (d*q) ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) → Q<q → ((2^(d*q)+1)/(2^d+1)).Prime
  obtain ⟨B,hB⟩ := h c hc.1 hc.2
  refine ⟨B,?_⟩
  intro q hq ho had hb
  obtain ⟨S,ha,hcard,hsub,hS,hbal⟩ := had
  have hd : d ≠ 0 := (Nat.two_pow_pos t).ne'
  have hx : 2 ≤ 2^d := Nat.le_self_pow hd 2
  let x := 2^d
  let z := (x^q+1)/(x+1)
  have hk : 3 ≤ q := by have := hq.two_le; obtain ⟨j,hj⟩ := ho; omega
  have hz := quotient_large hx hk ho
  have hdiv : x+1 ∣ x^q+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have he : (x+1)*z = 2^(d*q)+1 := by rw [pow_mul]; exact Nat.mul_div_cancel' hdiv
  rw [pow_mul]
  change z.Prime
  by_contra hn
  obtain ⟨p,r,hp,hr,hpr⟩ := composite_pair (by dsimp [z,x]; omega : 2 ≤ z) hn
  have hpb := index_le_factor hq ho hp ((dvd_mul_right p r).trans hpr)
  have hrb := index_le_factor hq ho hr ((dvd_mul_left r p).trans hpr)
  have hpair := hpr.trans (he ▸ dvd_mul_left z (x+1))
  have H := hB (d*q) S ha hcard hsub hS hbal p r hp hr hpair
  omega

theorem characterization : OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1 ↔ H1 ∧ H2 ∧ H3 :=
  ⟨fun h => ⟨inherited_necessary h,fermat_necessary h,quotient_necessary h⟩,
   fun ⟨h1,h2,h3⟩ => main h1 h2 h3⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3
