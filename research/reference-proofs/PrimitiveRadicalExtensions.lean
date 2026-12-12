import PrimitiveNondeficientRadical

/-!
# Prime-support certificates and the eight-prime radical bound

A primitive nondeficient integer has a shifted component below twice its
radical whenever at most seven prime divisors already give a limiting
abundancy above two. This applies to any number of distinct prime factors.
For exactly eight prime factors there are two remaining divisibility patterns.
-/

open scoped BigOperators

namespace OddPerfectResearch.PrimitiveRadical

/-- First integral power of `q` at least twice `R`, for `R>0` and `q>1`. -/
def firstComponentPower (R q : ℕ) : ℕ := q^(Nat.log q (2*R-1)+1)

theorem firstComponentPower_spec (R q : ℕ) (hR : 0<R) (hq : 1<q) :
    2*R ≤ firstComponentPower R q ∧
    ∀ e : ℕ, 2*R ≤ q^e → firstComponentPower R q ≤ q^e := by
  have h0 : 2*R-1 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self q h0
  have hhi : 2*R-1 < q^(Nat.log q (2*R-1)+1) := Nat.lt_pow_succ_log_self hq (2*R-1)
  change 2*R ≤ q^(Nat.log q (2*R-1)+1) ∧ _
  refine ⟨by omega, ?_⟩
  intro e he
  apply Nat.pow_le_pow_right (by omega : 0<q)
  by_contra! h
  have hpow := Nat.pow_le_pow_right (by omega : 0<q)
    (by omega : e ≤ Nat.log q (2*R-1))
  omega

/-- A test on the prime support alone. The product is the normalized
divisor sum at the smallest allowed powers, after removing one copy of `p`. -/
def supportProductObstruction (S : Finset ℕ) (p : ℕ) : Prop :=
  let R := S.prod id
  let F := ∏ q ∈ S, (q-1)
  2*(F:ℚ) ≤ (R:ℚ) * ∏ q ∈ S, (1-(if q=p then (p:ℚ) else 1)/(firstComponentPower R q:ℕ))

/-- A certified support yields a small component for every positive integer
with this support and all its proper divisors deficient. -/
theorem small_component_of_support_product (n : ℕ) (S : Finset ℕ) (p : ℕ)
    (hn : 0<n) (hs : n.primeFactors=S) (hp : p∈S)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hcert : supportProductObstruction S p) :
    ∃ q ∈ n.primeFactors, q^(n.factorization q+1) < 2*n.primeFactors.prod id := by
  classical
  subst S
  by_contra! hall
  let S := n.primeFactors
  let R := S.prod id
  let F := ∏ q ∈ S, (q-1)
  let w (q : ℕ) : ℚ := if q=p then p else 1
  let C (q : ℕ) : ℚ := firstComponentPower R q
  let W (q : ℕ) : ℚ := (q:ℚ)^(n.factorization q+1)
  have hR : 0<R := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hpoint (q : ℕ) (hq : q ∈ S) :
      0 ≤ 1-w q/C q ∧ 1-w q/C q ≤ 1-w q/W q := by
    have hpr := Nat.prime_of_mem_primeFactors hq
    obtain ⟨hmin,hleast⟩ := firstComponentPower_spec R q hR hpr.one_lt
    have hqR : q ≤ R := Nat.le_of_dvd hR (Finset.dvd_prod_of_mem id hq)
    have hcpos : 0 < C q := by
      dsimp only [C]
      exact_mod_cast (show 0<firstComponentPower R q by omega)
    have hw0 : 0 ≤ w q := by by_cases heq : q=p <;> simp [w,heq]
    have hwC : w q ≤ C q := by
      by_cases heq : q=p
      · subst q
        simpa only [w,ite_eq_left rfl,C] using
          (show (p:ℚ) ≤ (firstComponentPower R p:ℕ) by exact_mod_cast (show p ≤ _ by omega))
      · simpa only [w,ite_eq_right heq,C] using
          (show (1:ℚ) ≤ (firstComponentPower R q:ℕ) by exact_mod_cast (show 1 ≤ firstComponentPower R q by omega))
    have hCW : C q ≤ W q := by
      dsimp only [C,W]
      exact_mod_cast (hleast _ (hall q hq))
    exact ⟨sub_nonneg.mpr ((div_le_one hcpos).mpr hwC),
      sub_le_sub_left (div_le_div_of_nonneg_left hw0 hcpos hCW) 1⟩
  have hprod : (∏ q ∈ S, (1-w q/C q)) ≤ ∏ q ∈ S, (1-w q/W q) :=
    Finset.prod_le_prod₀ (fun q hq => (hpoint q hq).1) (fun q hq => (hpoint q hq).2)
  have hblock : 2*(F:ℚ) ≤ R*(∏ q ∈ S, (1-w q/C q)) := hcert
  have hstrict : (R:ℚ)*(∏ q ∈ S, (1-w q/W q)) < 2*F :=
    counterexample_deficient_product n p hn hp hprimitive
  exact (not_le_of_gt hstrict) (hblock.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg R)))

/-- The two old surviving supports pass the generic test with `p=3`. -/
theorem six_support_product_certificate :
    supportProductObstruction {3,5,17,257,117163,148727} 3 := by
  unfold supportProductObstruction
  decide +kernel

theorem seven_support_product_certificate :
    supportProductObstruction {3,5,17,353,929,104499937,418600093} 3 := by
  unfold supportProductObstruction
  decide +kernel

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

private def factor (R p q : ℕ) : ℚ :=
  (q:ℚ) * (1-(if q=p then (p:ℚ) else 1)/(firstComponentPower R q:ℕ)) / (q-1:ℕ)

private theorem criterion (S : Finset ℕ) (p : ℕ) (hpr : ∀ q ∈ S, 1<q) :
    supportProductObstruction S p ↔ 2 ≤ ∏ q ∈ S, factor (S.prod id) p q := by
  let R := S.prod id
  let F := ∏ q ∈ S, (q-1)
  let A := ∏ q ∈ S, (1-(if q=p then (p:ℚ) else 1)/(firstComponentPower R q:ℕ))
  have hF : 0 < F := Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (hpr q hq)
  have hprod : (∏ q ∈ S, factor R p q) = (R:ℚ)*A/F := by
    simp only [factor,Finset.prod_div_distrib,Finset.prod_mul_distrib,R,F,A,Nat.cast_prod,id_eq]
  change 2*(F:ℚ) ≤ (R:ℚ)*A ↔ 2 ≤ ∏ q ∈ S, factor R p q
  rw [hprod,le_div_iff₀ (by exact_mod_cast hF : (0:ℚ)<F)]

private theorem self_le_first (R q : ℕ) : q ≤ firstComponentPower R q :=
  Nat.le_self_pow (by omega : Nat.log q (2*R-1)+1 ≠ 0) q

private theorem factor_nonneg (R p q : ℕ) (hq : 1<q) : 0 ≤ factor R p q := by
  have hw : (if q=p then (p:ℚ) else 1) ≤ q := by
    by_cases heq : q=p
    · simp [heq]
    · simp only [ite_eq_right heq]
      exact_mod_cast hq.le
  have hlo : (q:ℚ) ≤ (firstComponentPower R q:ℕ) := by exact_mod_cast self_le_first R q
  have hpos : (0:ℚ)<(firstComponentPower R q:ℕ) := by exact_mod_cast ((Nat.zero_lt_of_lt hq).trans_le (self_le_first R q))
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr
    ((div_le_one hpos).mpr (hw.trans hlo)))) (Nat.cast_nonneg _)

private theorem factor_mono (R T p q : ℕ) (hR : 0<R) (hRT : R≤T) (hq : 1<q) :
    factor R p q ≤ factor T p q := by
  have hT := hR.trans_le hRT
  have hbound : 2*R ≤ firstComponentPower T q :=
    (Nat.mul_le_mul_left 2 hRT).trans (firstComponentPower_spec T q hT hq).1
  have hc := (firstComponentPower_spec R q hR hq).2 (Nat.log q (2*T-1)+1) hbound
  have hc' : (firstComponentPower R q:ℚ) ≤ (firstComponentPower T q:ℕ) := by
    exact_mod_cast (show firstComponentPower R q ≤ firstComponentPower T q from hc)
  have hpos : (0:ℚ)<(firstComponentPower R q:ℕ) := by exact_mod_cast ((Nat.zero_lt_of_lt hq).trans_le (self_le_first R q))
  have hw : 0 ≤ (if q=p then (p:ℚ) else 1) := by split <;> positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_left hw hpos hc') 1) (Nat.cast_nonneg q)) (Nat.cast_nonneg _)

private theorem one_le_factor (R p q : ℕ) (hq : 1<q) (hne : q≠p) : 1 ≤ factor R p q := by
  have hden : (0:ℚ) < (q-1:ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hq)
  have hpos : (0:ℚ) < (firstComponentPower R q:ℕ) := by exact_mod_cast ((Nat.zero_lt_of_lt hq).trans_le (self_le_first R q))
  have hterm : (q:ℚ)/(firstComponentPower R q:ℕ) ≤ 1 :=
    (div_le_one hpos).mpr (by exact_mod_cast self_le_first R q)
  unfold factor
  rw [ite_eq_right hne,le_div_iff₀ hden,one_mul,Nat.cast_sub hq.le,Nat.cast_one]
  calc
    (q:ℚ)-1 ≤ q - (q:ℚ)/(firstComponentPower R q:ℕ) := sub_le_sub_left hterm _
    _ = _ := by ring

/-- Once a support passes the product test with a specific removed prime,
the same removed prime certifies each of its prime-support supersets. -/
theorem supportProductObstruction_mono (S T : Finset ℕ) (p : ℕ) (hp : p∈S)
    (hST : S ⊆ T) (hpr : ∀ q ∈ T, 1<q) (hcert : supportProductObstruction S p) :
    supportProductObstruction T p := by
  let R := S.prod id
  let U := T.prod id
  have hR : 0<R := Finset.prod_pos fun q hq => Nat.zero_lt_of_lt (hpr q (hST hq))
  have hU : 0<U := Finset.prod_pos fun q hq => Nat.zero_lt_of_lt (hpr q hq)
  have hRU : R≤U := Nat.le_of_dvd hU (Finset.prod_dvd_prod_of_subset S T id hST)
  have hS := (criterion S p fun q hq => hpr q (hST hq)).mp hcert
  apply (criterion T p hpr).mpr
  apply hS.trans
  calc
    (∏ q ∈ S, factor R p q) ≤ ∏ q ∈ S, factor U p q :=
      Finset.prod_le_prod₀ (fun q hq => factor_nonneg _ _ _ (hpr q (hST hq)))
        (fun q hq => factor_mono _ _ _ _ hR hRU (hpr q (hST hq)))
    _ ≤ ∏ q ∈ T, factor U p q := Finset.prod_le_prod_of_subset_of_one_le₀ hST
      (fun q hq => factor_nonneg _ _ _ (hpr q (hST hq)))
      (fun q hq hnot => one_le_factor _ _ _ (hpr q hq) (fun he => hnot (he ▸ hp)))

/-- A fixed finite certificate applies to an arbitrary integer whose prime
support contains the certified set. There is no bound on the number of
additional primes, their sizes, or their exponents. -/
theorem small_component_of_certified_subset (n : ℕ) (S : Finset ℕ) (p : ℕ) (hn : 0<n)
    (hp : p∈S) (hS : S⊆n.primeFactors)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hcert : supportProductObstruction S p) :
    ∃ q ∈ n.primeFactors, q^(n.factorization q+1) < 2*n.primeFactors.prod id :=
  small_component_of_support_product n n.primeFactors p hn rfl (hS hp) hprimitive
    (supportProductObstruction_mono S n.primeFactors p hp hS
      (fun _ hq => (Nat.prime_of_mem_primeFactors hq).one_lt) hcert)

/-- Multiples of fifteen with at least one of seven, eleven, or thirteen
have a small component whenever their proper divisors are deficient. -/
theorem small_component_of_three_five_and_small_prime (n : ℕ) (hn : 0<n)
    (h3 : 3∣n) (h5 : 5∣n) (hother : 7∣n ∨ 11∣n ∨ 13∣n)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ q ∈ n.primeFactors, q^(n.factorization q+1) < 2*n.primeFactors.prod id := by
  have h3S : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,hn.ne'⟩
  have h5S : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.ne'⟩
  have use (r : ℕ) (hr : r.Prime) (hd : r∣n) (hc : supportProductObstruction {3,5,r} 3) :
      ∃ q ∈ n.primeFactors, q^(n.factorization q+1) < 2*n.primeFactors.prod id := by
    have hrS : r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hd,hn.ne'⟩
    refine small_component_of_certified_subset n {3,5,r} 3 hn (by simp) ?_ hprimitive hc
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> assumption
  rcases hother with h|h|h
  · exact use 7 (by decide) h (by unfold supportProductObstruction; decide +kernel)
  · exact use 11 (by decide) h (by unfold supportProductObstruction; decide +kernel)
  · exact use 13 (by decide) h (by unfold supportProductObstruction; decide +kernel)

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

/-- Nondeficiency forces the radical to exceed twice its totient whenever
the positive integer has a prime factor. -/
theorem nondeficient_radical_gap_pos (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id) :
    2*(∏ q ∈ n.primeFactors, (q-1)) < n.primeFactors.prod id := by
  classical
  let S := n.primeFactors
  let R := S.prod id
  let F := ∏ q ∈ S, (q-1)
  let W (q : ℕ) : ℚ := (q:ℚ)^(n.factorization q+1)
  have hW (q) (hq : q ∈ S) : 1 < W q := by
    have hlo := (Nat.prime_of_mem_primeFactors hq).one_lt
    have hpow := Nat.le_self_pow (by omega : n.factorization q+1 ≠ 0) q
    dsimp only [W]
    exact_mod_cast (hlo.trans_le hpow)
  have hprod : (∏ q ∈ S, (1-1/W q)) < 1 := by
    have h := Finset.prod_lt_prod_of_nonempty₀ (g := fun _ : ℕ => (1:ℚ))
      (f := fun q => 1-1/W q)
      (fun q hq => sub_pos.mpr ((div_lt_one (by linarith [hW q hq])).mpr (hW q hq)))
      (fun q hq => sub_lt_self 1 (one_div_pos.mpr (by linarith [hW q hq])))
      (show S.Nonempty from ⟨p,hp⟩)
    simpa only [Finset.prod_const_one] using h
  have hR : 0 < R := Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos
  have ha : 2*(F:ℚ) ≤ R*(∏ q ∈ S, (1-1/W q)) := counterexample_abundant_product n hn hnd
  have h : 2*(F:ℚ) < R := by
    simpa using ha.trans_lt (mul_lt_mul_of_pos_left hprod (by exact_mod_cast hR : (0:ℚ)<R))
  exact_mod_cast h

/-- Difference between the normalized abundancy test for `n` and that for
the proper divisor `n/p`, retaining all the factors away from `p`. -/
theorem primitive_surplus_window (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q-1)
    let W (q : ℕ) : ℚ := (q:ℚ)^(n.factorization q+1)
    let U := (R:ℚ)*(∏ q ∈ S, (1-1/W q)) - 2*F
    0 ≤ U ∧ U < (R:ℚ)*((p:ℚ)-1)/W p * ∏ q ∈ S.erase p, (1-1/W q) := by
  classical
  let S := n.primeFactors
  let R := S.prod id
  let F := ∏ q ∈ S, (q-1)
  let W (q : ℕ) : ℚ := (q:ℚ)^(n.factorization q+1)
  let g (q : ℕ) : ℚ := 1-1/W q
  let b (q : ℕ) : ℚ := 1-(if q=p then (p:ℚ) else 1)/W q
  let C := ∏ q ∈ S.erase p, g q
  have he : (∏ q ∈ S.erase p, b q) = C := Finset.prod_congr rfl fun q hq => by
    simp [b, g, (Finset.mem_erase.mp hq).1]
  have hb : (∏ q ∈ S, b q) = C*(1-(p:ℚ)/W p) := by
    rw [← Finset.prod_erase_mul S b hp, he]
    simp [b]
  have hg : (∏ q ∈ S, g q) = C*(1-1/W p) := (Finset.prod_erase_mul S g hp).symm
  have ha : 2*(F:ℚ) ≤ R*(∏ q ∈ S, g q) := counterexample_abundant_product n hn hnd
  have hd : (R:ℚ)*(∏ q ∈ S, b q) < 2*F := counterexample_deficient_product n p hn hp hprimitive
  refine ⟨sub_nonneg.mpr ha, ?_⟩
  calc
    (R:ℚ)*(∏ q ∈ S, g q) - 2*F < R*(∏ q ∈ S, g q) - R*(∏ q ∈ S, b q) :=
      sub_lt_sub_left hd _
    _ = (R:ℚ)*((p:ℚ)-1)/W p*C := by rw [hg,hb]; ring

/-- An unrounded interval for the integer radical gap. The size of the
interval retains the complete product over all prime factors other than `p`.
It holds for every primitive nondeficient positive input and every `p∣n`. -/
theorem primitive_radical_gap_window (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q-1)
    let W (q : ℕ) : ℚ := (q:ℚ)^(n.factorization q+1)
    let A := (R:ℚ)*(1 - ∏ q ∈ S, (1-1/W q))
    let Δ := ((R-2*F:ℕ):ℚ)
    A ≤ Δ ∧ Δ < A + (R:ℚ)*((p:ℚ)-1)/W p * ∏ q ∈ S.erase p, (1-1/W q) := by
  obtain ⟨hl,hu⟩ := primitive_surplus_window n p hn hp hnd hprimitive
  have hFR := nondeficient_radical_gap_pos n p hn hp hnd
  dsimp only at hl hu ⊢
  rw [Nat.cast_sub hFR.le, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith only [hl,hu]

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

/-- A sufficient reduction of the entire primitive-component radical
problem to explicit product tests on inclusion-minimal prime supports.
The finite test uses only the primes of the support, without valuations
of a prospective primitive nondeficient number. -/
theorem component_bound_of_minimal_support_certificates
    (hcheck : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      2*(∏ q ∈ S, (q-1)) < S.prod id →
      (∀ T : Finset ℕ, T ⊂ S → T.prod id ≤ 2*(∏ q ∈ T, (q-1))) →
      ∃ p ∈ S, supportProductObstruction S p)
    (n : ℕ) (hn : 0<n) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  have hn1 : n≠1 := by rintro rfl; norm_num at hnd
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn1
  have hpS : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
  have hgain := nondeficient_radical_gap_pos n p hn hpS hnd
  let eligible (k : ℕ) := ∃ S : Finset ℕ, S ⊆ n.primeFactors ∧ S.card=k ∧
    2*(∏ q ∈ S, (q-1)) < S.prod id
  have he : ∃ k, eligible k :=
    ⟨n.primeFactors.card,n.primeFactors,Finset.Subset.rfl,rfl,hgain⟩
  obtain ⟨S,hSn,hcard,hS⟩ := Nat.find_spec he
  have hminimal (T : Finset ℕ) (hTS : T ⊂ S) : T.prod id ≤ 2*(∏ q ∈ T, (q-1)) := by
    by_contra! hT
    have heT : eligible T.card := ⟨T,hTS.subset.trans hSn,rfl,hT⟩
    have hlo := Nat.find_min' he heT
    have hstrict := Finset.card_lt_card hTS
    omega
  obtain ⟨r,hr,hcert⟩ := hcheck S (fun q hq => Nat.prime_of_mem_primeFactors (hSn hq)) hS hminimal
  exact small_component_of_certified_subset n S r hn hr hSn hprimitive hcert

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical.EightWithoutThree

private abbrev decreased (xs : List ℕ) : ℕ := (xs.map (·-1)).prod

private theorem decreased_le (xs : List ℕ) : decreased xs ≤ xs.prod := by
  induction xs with
  | nil => simp [decreased]
  | cons p tail ih => exact Nat.mul_le_mul (Nat.sub_le p 1) ih

private theorem decreased_lt (xs : List ℕ) (hne : xs ≠ []) (hp : ∀ u ∈ xs, 0 < u) :
    decreased xs < xs.prod := by
  cases xs with
  | nil => contradiction
  | cons p tail =>
    have hpt : 0 < tail.prod := List.prod_pos (fun q hq => hp q (by simp [hq]))
    have hpp : 0 < p := hp p (by simp)
    exact (Nat.mul_le_mul_left (p-1) (decreased_le tail)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega : p-1<p) hpt)

private theorem below_prefix (g P D : ℕ) (xs : List ℕ) (hd : g < D) (hne : xs ≠ [])
    (hp : ∀ u ∈ xs, 0 < u) (h : P*xs.prod = D*decreased xs+g) : P < D := by
  by_contra! hpd
  have h1 := Nat.mul_le_mul_left D (Nat.succ_le_of_lt (decreased_lt xs hne hp))
  have h2 := Nat.mul_le_mul_right xs.prod hpd
  rw [Nat.mul_succ] at h1
  omega

/-- Comparing each remaining prime with a putative smallest prime gives a single
power inequality. -/
private theorem ratio_compare (p : ℕ) (xs : List ℕ) (hp : 0 < p)
    (hx : ∀ t ∈ xs, p ≤ t) :
    (p-1)^xs.length * xs.prod ≤ p^xs.length * decreased xs := by
  induction xs with
  | nil => simp [decreased]
  | cons u xs ih =>
    have hu := hx u (by simp)
    have hu' : 0 < u := hp.trans_le hu
    have hterm : (p-1)*u ≤ p*(u-1) := by zify [hp,hu']; nlinarith
    have hrest := ih (fun y hy => hx y (by simp [hy]))
    simpa only [List.length_cons, List.prod_cons, List.map_cons, decreased, pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul hterm hrest

private theorem bernoulli_step (p n : ℕ) (hp : 0 < p) :
    p*p^n ≤ p*(p-1)^n + n*p^n := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, p = u+1 := ⟨p-1,by omega⟩
  simp only [Nat.add_one_sub_one]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.mul_le_mul_right u ih
    have h2 := Nat.mul_le_mul_left (n*(u+1)^n) (Nat.le_succ u)
    simp only [pow_succ]
    nlinarith only [h1,h2]

private theorem upper_bound (p n P D : ℕ) (hp : 0 < p) (hpd : P < D)
    (h : D*(p-1)^n < P*p^n) : p ≤ n*D/(D-P) := by
  have hb := Nat.mul_le_mul_left D (bernoulli_step p n hp)
  have hg := Nat.mul_lt_mul_of_pos_left h hp
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpd)).mpr
  by_contra! bad
  have hbad := Nat.mul_le_mul_right (p^n) bad.le
  zify [hpd.le] at hbad
  zify at hb hg
  nlinarith only [hbad,hb,hg]

private theorem prefix_gcd (g P D n m : ℕ) (h : P*n=D*m+g) : Nat.gcd P D ∣ g := by
  have hl := dvd_mul_of_dvd_left (Nat.gcd_dvd_left P D) n
  have hr := dvd_mul_of_dvd_left (Nat.gcd_dvd_right P D) m
  rw [h] at hl
  exact (Nat.dvd_add_right hr).mp hl

/-- Possible next primes after a fixed prefix, with `rem` factors still to choose. -/
private def options (g P D last rem : ℕ) : List ℕ :=
  (List.range (rem*D/(D-P)+1)).filter fun p =>
    last < p && P*p < D*(p-1) && Nat.gcd (P*p) (D*(p-1)) ∣ g &&
      D*(p-1)^rem < P*p^rem && p.Prime

private theorem option_mem (g P D last p : ℕ) (hg : 0<g) (xs : List ℕ) (hp : p.Prime)
    (hd : g < D) (hl : last < p) (hne : xs ≠ []) (hx : ∀ t ∈ xs, p ≤ t)
    (heq : P*p*xs.prod=D*(p-1)*decreased xs+g) :
    p ∈ options g P D last (xs.length+1) := by
  let ys := p::xs
  have hy : ∀ t ∈ ys, p ≤ t := by simpa [ys] using hx
  have heq' : P*ys.prod=D*decreased ys+g := by simpa [ys,decreased,mul_assoc] using heq
  have hpd := below_prefix g P D ys hd (by simp [ys]) (fun t ht => hp.pos.trans_le (hy t ht)) heq'
  have hp' : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hdnext : g < D*(p-1) := by nlinarith [Nat.mul_le_mul_left D hp']
  have hnext := below_prefix g (P*p) (D*(p-1)) xs hdnext hne
    (fun t ht => hp.pos.trans_le (hx t ht)) heq
  have hexc : D*decreased ys < P*ys.prod := by omega
  have hpow : D*(p-1)^ys.length < P*p^ys.length := by
    have h1 := Nat.mul_le_mul_left D (ratio_compare p ys hp.pos hy)
    have h2 := Nat.mul_lt_mul_of_pos_left hexc (pow_pos hp.pos ys.length)
    by_contra! hn
    have h3 := Nat.mul_le_mul_right ys.prod hn
    nlinarith only [h1,h2,h3]
  have hub := upper_bound p ys.length P D hp.pos hpd hpow
  have hlen : ys.length=xs.length+1 := rfl
  rw [hlen] at hpow hub
  simp only [options, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨by omega,⟨⟨⟨⟨hl,hnext⟩,prefix_gcd g _ _ _ _ heq⟩,hpow⟩,hp⟩⟩

private def run (g P D last : ℕ) : ℕ → Bool
  | 0 =>
    let r := (D-g)/(D-P)
    decide (last<r ∧ P*r=D*(r-1)+g ∧ r.Prime)
  | k+1 => (options g P D last (k+2)).any fun q =>
      run g (P*q) (D*(q-1)) q k

private theorem run_of_gap (g k P D last : ℕ) (xs : List ℕ) (hg : 0<g) (hd : g<D)
    (hlen : xs.length=k+1) (hpr : ∀ x ∈ xs, x.Prime)
    (ho : (last::xs).Pairwise (·<·)) (he : P*xs.prod=D*decreased xs+g) :
    run g P D last k = true := by
  induction k generalizing P D last xs with
  | zero =>
    cases xs with
    | nil => simp at hlen
    | cons r rs =>
      have hempty : rs=[] := by simpa using hlen
      subst rs
      have hr : r.Prime := hpr r (by simp)
      have hl : last<r := (List.pairwise_cons.mp ho).1 r (by simp)
      have heq : P*r=D*(r-1)+g := by simpa [decreased] using he
      have hpd := below_prefix g P D [r] hd (by simp) (by simpa using hr.pos) he
      have hstep : D*(r-1)+D=D*r := by rw [←Nat.mul_add_one, Nat.sub_add_cancel hr.one_le]
      have hmul : (D-P)*r = D-g := by rw [Nat.sub_mul]; omega
      have hrval : r=(D-g)/(D-P) := by rw [←hmul,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hpd)]
      change decide _ = true
      rw [←hrval]
      exact decide_eq_true ⟨hl,heq,hr⟩
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons p xs =>
      have hp := hpr p (by simp)
      have hlen' : xs.length=k+1 := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      have hne : xs≠[] := by rintro rfl; simp at hlen'
      obtain ⟨hl,ho'⟩ := List.pairwise_cons.mp ho
      have hpg := (List.pairwise_cons.mp ho').1
      have hrest : P*p*xs.prod=D*(p-1)*decreased xs+g := by simpa [decreased,mul_assoc] using he
      have hmem := option_mem g P D last p hg xs hp hd (hl p (by simp)) hne
        (fun t ht => (hpg t ht).le) hrest
      have hn : g < D*(p-1) := by
        exact hd.trans_le (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt))
      apply List.any_eq_true.mpr
      refine ⟨p, ?_, ih (P*p) (D*(p-1)) p xs hn hlen'
        (fun t ht => hpr t (by simp [ht])) ho' hrest⟩
      simpa only [hlen'] using hmem

/-- An eight-prime support with first factor five cannot have any of the
three allowable gaps. The finite search tests all remaining six choices,
then recovers the unique final factor by division. -/
theorem no_completion (xs : List ℕ) (g : ℕ) (hg : g=1 ∨ g=3 ∨ g=5) (hlen : xs.length=7)
    (hpr : ∀ x ∈ xs, x.Prime) (ho : (5::xs).Pairwise (·<·))
    (he : 5*xs.prod=8*(xs.map (·-1)).prod+g) : False := by
  have ht := run_of_gap g 6 5 8 5 xs (by omega) (by omega) hlen hpr ho he
  rcases hg with rfl|rfl|rfl
  · exact Bool.noConfusion ((by decide +kernel : run 1 5 8 5 6 = false).symm.trans ht)
  · exact Bool.noConfusion ((by decide +kernel : run 3 5 8 5 6 = false).symm.trans ht)
  · exact Bool.noConfusion ((by decide +kernel : run 5 5 8 5 6 = false).symm.trans ht)

private def existsThrough (M : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range (M/32+1)).any fun i => (List.range 32).any fun j =>
    let x := i*32+j
    decide (x≤M) && test x

private theorem existsThrough_true (M : ℕ) (test : ℕ → Bool) (q : ℕ) (hu : q≤M)
    (h : test q=true) : existsThrough M test=true := by
  have hlo : q/32≤M/32 := Nat.div_le_div_right hu
  have hm := Nat.mod_lt q (by decide : 0<32)
  have he : q/32*32+q%32=q := by omega
  exact List.any_eq_true.mpr ⟨q/32,List.mem_range.mpr (by omega),
    List.any_eq_true.mpr ⟨q%32,List.mem_range.mpr hm,by simp [he,hu,h]⟩⟩

/-- Equivalent necessary search with blocks of 32 at the penultimate
prime. The final two factors are tested for primality only when they
satisfy the integer equation. -/
private def fastRun (g P D last : ℕ) : ℕ → Bool
  | 0 => run g P D last 0
  | 1 =>
    existsThrough (2*D/(D-P)) fun q =>
      let r := (D*(q-1)-g)/(D*(q-1)-P*q)
      decide (last<q ∧ q<r ∧ P*q*r=D*(q-1)*(r-1)+g ∧ q.Prime ∧ r.Prime)
  | k+2 => (options g P D last (k+3)).any fun q =>
      fastRun g (P*q) (D*(q-1)) q (k+1)

private theorem fastRun_of_run (g k P D last : ℕ) (h : run g P D last k=true) :
    fastRun g P D last k=true := by
  induction k generalizing P D last with
  | zero => exact h
  | succ k ih =>
    cases k with
    | zero =>
      change (options g P D last 2).any _ = true at h
      obtain ⟨q,hq,ht⟩ := List.any_eq_true.mp h
      have hu : q<2*D/(D-P)+1 := List.mem_range.mp (List.mem_filter.mp hq).1
      have hf := (List.mem_filter.mp hq).2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hf
      let r := (D*(q-1)-g)/(D*(q-1)-P*q)
      have ht' : q<r ∧ P*q*r=D*(q-1)*(r-1)+g ∧ r.Prime := of_decide_eq_true ht
      apply existsThrough_true _ _ q (by omega)
      exact decide_eq_true ⟨hf.1.1.1.1,ht'.1,ht'.2.1,hf.2,ht'.2.2⟩
    | succ k =>
      obtain ⟨q,hq,ht⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨q,hq,ih (P*q) (D*(q-1)) q ht⟩

end OddPerfectResearch.PrimitiveRadical.EightWithoutThree

namespace OddPerfectResearch.PrimitiveRadical.EightWithoutThree

set_option maxRecDepth 8192 in
/-- The entire gap-three search after an initial three, with all other
seven primes at least eleven. Each last partner is recovered by division. -/
theorem no_completion_after_three_above_seven (xs : List ℕ) (hlen : xs.length=7)
    (hpr : ∀ x ∈ xs, x.Prime) (ho : (7::xs).Pairwise (·<·))
    (he : 3*xs.prod=4*(xs.map (·-1)).prod+3) : False := by
  have ht := run_of_gap 3 6 3 4 7 xs (by decide) (by decide) hlen hpr ho he
  have hf := fastRun_of_run 3 6 3 4 7 ht
  exact Bool.noConfusion ((by decide +kernel : fastRun 3 3 4 7 6 = false).symm.trans hf)

end OddPerfectResearch.PrimitiveRadical.EightWithoutThree

namespace OddPerfectResearch.PrimitiveRadical.EightWithoutThree

private theorem compare_products (lower actual : List ℕ)
    (h : List.Forall₂ (fun a b => 0<a ∧ a≤b) lower actual) :
    (lower.map (·-1)).prod * actual.prod ≤ lower.prod * (actual.map (·-1)).prod := by
  induction h with
  | nil => simp
  | @cons a b ls rs hab _ ih =>
    have hb : 0<b := hab.1.trans_le hab.2
    have term : (a-1)*b ≤ a*(b-1) := by zify [hab.1,hb]; nlinarith only [hab.2]
    simpa only [List.map_cons, List.prod_cons, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using Nat.mul_le_mul term ih

private theorem first_eq_five (a b c d e f q r : ℕ) (ha : 5≤a) (oa : Odd a)
    (ab : a+2≤b) (bc : b+2≤c) (cd : c+2≤d) (de : d+2≤e) (ef : e+2≤f)
    (fq : f+2≤q) (qr : q+2≤r)
    (hgain : 2*([a,b,c,d,e,f,q,r].map (·-1)).prod < [a,b,c,d,e,f,q,r].prod) :
    a=5 := by
  by_contra hne
  obtain ⟨z,hz⟩ := oa
  have h7 : 7≤a := by omega
  let lo : List ℕ := [7,9,11,13,15,17,19,21]
  let xs : List ℕ := [a,b,c,d,e,f,q,r]
  have hcmp := compare_products lo xs (by simp [List.forall₂_cons,lo,xs]; omega)
  have hnum : lo.prod ≤ 2*(lo.map (·-1)).prod := by decide
  have hden : 0 < (lo.map (·-1)).prod := by decide
  have hstrict := Nat.mul_lt_mul_of_pos_left hgain hden
  have hfinish := Nat.mul_le_mul_right (xs.map (·-1)).prod hnum
  change (lo.map (·-1)).prod * (2*(xs.map (·-1)).prod) < (lo.map (·-1)).prod*xs.prod at hstrict
  nlinarith only [hstrict,hcmp,hfinish]

end OddPerfectResearch.PrimitiveRadical.EightWithoutThree

namespace OddPerfectResearch.PrimitiveRadical

/-- A positive primitive nondeficient integer with eight distinct prime
factors has a shifted component below twice its radical whenever three is
absent from its prime factorization. -/
theorem eight_prime_case_of_not_three_dvd (n : ℕ) (hn : 0<n) (hcard : n.primeFactors.card=8)
    (hthree : ¬3∣n) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  rcases Nat.even_or_odd n with heven|hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_contra! hall
  let f := n.primeFactors.orderEmbOfFin hcard
  have hf (i : Fin 8) : f i ∈ n.primeFactors := n.primeFactors.orderEmbOfFin_mem hcard i
  have hp (i : Fin 8) : (f i).Prime := Nat.prime_of_mem_primeFactors (hf i)
  have ho (i : Fin 8) : Odd (f i) := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hf i))
  have hj (i j : Fin 8) (hij : i<j) : f i+2≤f j := by
    have h := f.strictMono hij
    obtain ⟨s,hs⟩ := ho i
    obtain ⟨t,ht⟩ := ho j
    omega
  let ps : List ℕ := [f 1,f 2,f 3,f 4,f 5,f 6,f 7]
  let xs := f 0::ps
  have hprod (u : ℕ → ℕ) : n.primeFactors.prod u = (xs.map u).prod := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [n.primeFactors.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 8, u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ,xs,ps]
  have hR : n.primeFactors.prod id = xs.prod := by simpa using hprod id
  have hF := hprod (fun q => q-1)
  obtain ⟨hfr,hshort⟩ := counterexample_gap n (f 0) hn (hf 0) hnd hprimitive hall
  have hoddgap := odd_radical_gap n hodd hfr
  rw [hR,hF] at hfr hoddgap hshort
  have hlow : 5 ≤ f 0 := by
    have h := (hp 0).two_le
    have hd := Nat.dvd_of_mem_primeFactors (hf 0)
    have hne : f 0 ≠ 3 := fun hz => hthree (hz ▸ hd)
    obtain ⟨s,hs⟩ := ho 0
    omega
  have h01 := hj 0 1 (by decide)
  have h12 := hj 1 2 (by decide)
  have h23 := hj 2 3 (by decide)
  have h34 := hj 3 4 (by decide)
  have h45 := hj 4 5 (by decide)
  have h56 := hj 5 6 (by decide)
  have h67 := hj 6 7 (by decide)
  have h5 : f 0=5 := EightWithoutThree.first_eq_five (f 0) (f 1) (f 2) (f 3)
    (f 4) (f 5) (f 6) (f 7) hlow (ho 0) h01 h12 h23 h34 h45 h56 h67 hfr
  let g := xs.prod-2*(xs.map (·-1)).prod
  have hg : g=1 ∨ g=3 ∨ g=5 := by
    rw [hcard,h5] at hshort
    obtain ⟨j,hj⟩ := hoddgap
    dsimp only [g]
    omega
  have hsort : (5::ps).Pairwise (·<·) := by
    simp [ps,List.pairwise_cons]
    omega
  have hpr (x : ℕ) (hx : x∈ps) : x.Prime := by
    simp [ps] at hx
    rcases hx with h|h|h|h|h|h|h <;> subst x <;>
      first | exact hp 1 | exact hp 2 | exact hp 3 | exact hp 4 | exact hp 5 | exact hp 6 | exact hp 7
  have he : xs.prod = 2*(xs.map (·-1)).prod+g := by
    dsimp only [g]
    omega
  have hEq : 5*ps.prod = 8*(ps.map (·-1)).prod+g := by
    simp only [xs,h5,List.prod_cons,List.map_cons,show 5-1=4 by decide] at he
    nlinarith only [he]
  exact EightWithoutThree.no_completion ps g hg rfl hpr hsort hEq

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

/-- For eight distinct prime factors, the radical bound holds unless the
integer is a multiple of fifteen or twenty-one. -/
theorem eight_prime_case_unless_fifteen_or_twentyone (n : ℕ) (hn : 0<n)
    (hcard : n.primeFactors.card=8) (h15 : ¬15∣n) (h21 : ¬21∣n)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  by_cases hnotthree : ¬3∣n
  · exact eight_prime_case_of_not_three_dvd n hn hcard hnotthree hnd hprimitive
  have hthree : 3∣n := Classical.not_not.mp hnotthree
  have hnotfive : ¬5∣n := fun h =>
    h15 ((show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd hthree h)
  have hnotseven : ¬7∣n := fun h =>
    h21 ((show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd hthree h)
  rcases Nat.even_or_odd n with heven|hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_contra! hall
  let f := n.primeFactors.orderEmbOfFin hcard
  have hf (i : Fin 8) : f i ∈ n.primeFactors := n.primeFactors.orderEmbOfFin_mem hcard i
  have hp (i : Fin 8) : (f i).Prime := Nat.prime_of_mem_primeFactors (hf i)
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hthree,hn.ne'⟩
  have hz : f 0=3 := by
    have hle : f 0 ≤ 3 := by
      calc f 0 = n.primeFactors.min' ⟨3,h3⟩ := Finset.orderEmbOfFin_zero hcard (by decide)
           _ ≤ 3 := Finset.min'_le _ 3 h3
    have hlo := (hp 0).two_le
    obtain ⟨j,hj⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hf 0))
    omega
  have hfirst : 7<f 1 := by
    have hlt := f.strictMono (by decide : (0:Fin 8)<1)
    have hd := Nat.dvd_of_mem_primeFactors (hf 1)
    have h5 : f 1 ≠ 5 := fun he => hnotfive (he ▸ hd)
    have h7 : f 1 ≠ 7 := fun he => hnotseven (he ▸ hd)
    obtain ⟨j,hj⟩ := hodd.of_dvd_nat hd
    omega
  let ps : List ℕ := [f 1,f 2,f 3,f 4,f 5,f 6,f 7]
  let xs := f 0::ps
  have hprod (u : ℕ → ℕ) : n.primeFactors.prod u = (xs.map u).prod := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [n.primeFactors.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 8, u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ,xs,ps]
  have hR : n.primeFactors.prod id = xs.prod := by simpa using hprod id
  have hF := hprod (fun q => q-1)
  obtain ⟨hfr,hshort⟩ := counterexample_gap n 3 hn h3 hnd hprimitive hall
  have ho := odd_radical_gap n hodd hfr
  have hnotone := SevenFermat.gap_ne_one_of_three_mem n.primeFactors h3
    (fun _ hq => Nat.prime_of_mem_primeFactors hq)
  rw [hcard] at hshort
  obtain ⟨k,hk⟩ := ho
  have he : n.primeFactors.prod id = 2*(∏ x ∈ n.primeFactors, (x-1))+3 := by omega
  rw [hR,hF] at he
  have hEq : 3*ps.prod = 4*(ps.map (·-1)).prod+3 := by
    simp only [xs,hz,List.prod_cons,List.map_cons,show 3-1=2 by decide] at he
    nlinarith only [he]
  have hpr (x : ℕ) (hx : x∈ps) : x.Prime := by
    simp [ps] at hx
    rcases hx with h|h|h|h|h|h|h <;> subst x <;>
      first | exact hp 1 | exact hp 2 | exact hp 3 | exact hp 4 | exact hp 5 | exact hp 6 | exact hp 7
  have h12 := f.strictMono (by decide : (1:Fin 8)<2)
  have h23 := f.strictMono (by decide : (2:Fin 8)<3)
  have h34 := f.strictMono (by decide : (3:Fin 8)<4)
  have h45 := f.strictMono (by decide : (4:Fin 8)<5)
  have h56 := f.strictMono (by decide : (5:Fin 8)<6)
  have h67 := f.strictMono (by decide : (6:Fin 8)<7)
  have hsort : (7::ps).Pairwise (·<·) := by
    simp [ps,List.pairwise_cons]
    omega
  exact EightWithoutThree.no_completion_after_three_above_seven ps rfl hpr hsort hEq

/-- The radical conclusion holds for all positive primitive nondeficient
inputs with at most eight prime factors and with three absent. -/
theorem at_most_eight_prime_case_of_not_three_dvd (n : ℕ) (hn : 0<n)
    (hcard : n.primeFactors.card≤8) (hthree : ¬3∣n) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  by_cases h8 : n.primeFactors.card=8
  · exact eight_prime_case_of_not_three_dvd n hn h8 hthree hnd hprimitive
  by_cases h7 : n.primeFactors.card=7
  · exact seven_prime_case_of_not_three_dvd n hn h7 hthree hnd hprimitive
  · exact at_most_six_prime_case n hn (by omega) hnd hprimitive

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical.FourSupport

private theorem compare_products (lo xs : List ℕ) (h : List.Forall₂ (fun a b => 0<a ∧ a≤b) lo xs) :
    (lo.map (·-1)).prod*xs.prod ≤ lo.prod*(xs.map (·-1)).prod := by
  induction h with
  | nil => simp
  | @cons a b ls rs hpair _ ih =>
    have hb : 0<b := hpair.1.trans_le hpair.2
    have hs : (a-1)*b ≤ a*(b-1) := by zify [hpair.1,hb]; nlinarith only [hpair.2]
    simpa only [List.map_cons,List.prod_cons,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      using Nat.mul_le_mul hs ih

private theorem cap (lo xs : List ℕ) (hm : List.Forall₂ (fun a b => 0<a ∧ a≤b) lo xs)
    (hpos : 0 < (lo.map (·-1)).prod) (hsmall : lo.prod ≤ 2*(lo.map (·-1)).prod)
    (hlarge : 2*(xs.map (·-1)).prod < xs.prod) : False := by
  have hc := compare_products _ _ hm
  have hl := Nat.mul_lt_mul_of_pos_left hlarge hpos
  have hu := Nat.mul_le_mul_right (xs.map (·-1)).prod hsmall
  nlinarith only [hc,hl,hu]

private instance (S : Finset ℕ) (p : ℕ) : Decidable (supportProductObstruction S p) := by
  unfold supportProductObstruction
  infer_instance

private def row (b c : ℕ) : Bool :=
  let P := 3*b*c
  let D := 4*(b-1)*(c-1)
  (List.range (D/(D-P)+1)).all fun d =>
    if c<d ∧ d.Prime ∧ D*(d-1)<P*d then decide (supportProductObstruction {3,b,c,d} 3)
    else true

private def pairs : List (ℕ × ℕ) := [(5,17),(5,19),(5,23),(5,29),(5,31),(7,11),(7,13)]

private theorem all_rows : (pairs.all fun bc => row bc.1 bc.2) = true := by decide +kernel

private theorem from_row (b c d : ℕ) (hbc : (b,c)∈pairs) (hd : d.Prime) (hcd : c<d)
    (hbase : 3*b*c < 4*(b-1)*(c-1)) (hgain : 4*(b-1)*(c-1)*(d-1) < 3*b*c*d) :
    supportProductObstruction {3,b,c,d} 3 := by
  let P := 3*b*c
  let D := 4*(b-1)*(c-1)
  have hpd : P<D := hbase
  have he : D*(d-1)+D=D*d := by rw [←Nat.mul_add_one,Nat.sub_add_cancel hd.one_le]
  have hgain' : D*(d-1)<P*d := hgain
  have hsmall : (D-P)*d<D := by rw [Nat.sub_mul]; omega
  have hdle : d≤D/(D-P) := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpd)).mpr
    rw [Nat.mul_comm]
    exact hsmall.le
  have rr := List.all_eq_true.mp all_rows (b,c) hbc
  have hpoint := List.all_eq_true.mp rr d (List.mem_range.mpr (show d<D/(D-P)+1 by omega))
  simpa [P,D,hcd,hd,hgain] using hpoint

private theorem odd_gap {p q : ℕ} (podd : Odd p) (qodd : Odd q) (hlt : p<q) : p+2≤q := by
  obtain ⟨i,hi⟩ := podd
  obtain ⟨j,hj⟩ := qodd
  omega

/-- Every four distinct odd primes whose limiting abundancy exceeds two
pass the exact support certificate at the least prime. -/
theorem certified (a b c d : ℕ) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d) (ab : a<b) (bc : b<c) (cd : c<d)
    (hg : 2*(a-1)*(b-1)*(c-1)*(d-1) < a*b*c*d) :
    supportProductObstruction {a,b,c,d} a := by
  have ab' := odd_gap oa ob ab
  have bc' := odd_gap ob oc bc
  have cd' := odd_gap oc od cd
  have hgain : 2*([a,b,c,d].map (·-1)).prod < [a,b,c,d].prod := by
    simpa [mul_assoc] using hg
  have ha : a=3 := by
    by_contra na
    obtain ⟨s,hs⟩ := oa
    have pp := pa.two_le
    have five : 5≤a := by omega
    exact cap [5,7,9,11] [a,b,c,d] (by simp [List.forall₂_cons]; omega)
      (by decide) (by decide) hgain
  subst a
  have hb : b=5 ∨ b=7 := by
    have h11 : b<11 := by
      by_contra! big
      exact cap [3,11,13,15] [3,b,c,d] (by simp [List.forall₂_cons]; omega)
        (by decide) (by decide) hgain
    have n9 : b≠9 := fun h => (show ¬Nat.Prime 9 by decide) (h ▸ pb)
    obtain ⟨s,hs⟩ := ob
    omega
  have hpr (x : ℕ) (hx : x ∈ ({3,b,c,d}:Finset ℕ)) : 1<x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · decide
    · exact pb.one_lt
    · exact pc.one_lt
    · exact pd.one_lt
  rcases hb with rfl|rfl
  · have hu : c≤31 := by
      by_contra! big
      exact cap [3,5,32,32] [3,5,c,d] (by simp [List.forall₂_cons]; omega)
        (by decide) (by decide) hgain
    by_cases hs : c≤13
    · have hc : c=7 ∨ c=11 ∨ c=13 := by
        interval_cases c <;> first | decide | norm_num at pc
      apply supportProductObstruction_mono {3,5,c} {3,5,c,d} 3 (by simp) _ hpr
      · rcases hc with rfl|rfl|rfl <;> decide +kernel
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
        omega
    · have hc : c=17 ∨ c=19 ∨ c=23 ∨ c=29 ∨ c=31 := by
        interval_cases c <;> first | decide | norm_num at pc
      apply from_row 5 c d _ pd cd _ _
      · rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
      · omega
      · simpa using hg
  · have hu : c≤15 := by
      by_contra! big
      exact cap [3,7,16,16] [3,7,c,d] (by simp [List.forall₂_cons]; omega)
        (by decide) (by decide) hgain
    have hc : c=11 ∨ c=13 := by
      interval_cases c <;> first | decide | norm_num at pc
    apply from_row 7 c d _ pd cd _ _
    · rcases hc with rfl|rfl <;> decide
    · omega
    · simpa using hg

end OddPerfectResearch.PrimitiveRadical.FourSupport

namespace OddPerfectResearch.PrimitiveRadical

/-- The product test covers every four-element odd prime support whose
limiting abundancy exceeds two. This statement concerns the support alone. -/
theorem four_odd_support_certificate (S : Finset ℕ) (hcard : S.card=4)
    (hpr : ∀ q ∈ S, q.Prime) (hodd : ∀ q ∈ S, Odd q)
    (hgain : 2*(∏ q ∈ S, (q-1)) < S.prod id) :
    ∃ p ∈ S, supportProductObstruction S p := by
  classical
  let f := S.orderEmbOfFin hcard
  have hf (i : Fin 4) : f i∈S := S.orderEmbOfFin_mem hcard i
  have hprod (u : ℕ → ℕ) : S.prod u = u (f 0)*u (f 1)*u (f 2)*u (f 3) := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [S.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 4, u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ,mul_assoc]
  have hR := hprod id
  have hF := hprod (fun q => q-1)
  have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have hS : S={f 0,f 1,f 2,f 3} := by
    rw [←S.image_orderEmbOfFin_univ hcard,hu]
    simp [f]
  refine ⟨f 0,hf 0,?_⟩
  rw [hS]
  apply FourSupport.certified (f 0) (f 1) (f 2) (f 3)
    (hpr _ (hf 0)) (hpr _ (hf 1)) (hpr _ (hf 2)) (hpr _ (hf 3))
    (hodd _ (hf 0)) (hodd _ (hf 1)) (hodd _ (hf 2)) (hodd _ (hf 3))
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
  rw [hF,hR] at hgain
  simpa only [id_eq,mul_assoc] using hgain

/-- With no restriction on its other prime factors, an integer with
all proper divisors deficient has a small component if four of its odd
prime factors have limiting abundancy above two. -/
theorem small_component_of_four_prime_subset (n : ℕ) (hn : 0<n) (S : Finset ℕ)
    (hcard : S.card=4) (hS : S⊆n.primeFactors) (hodd : ∀ q ∈ S, Odd q)
    (hgain : 2*(∏ q ∈ S, (q-1)) < S.prod id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  obtain ⟨p,hp,hcert⟩ := four_odd_support_certificate S hcard
    (fun _ hq => Nat.prime_of_mem_primeFactors (hS hq)) hodd hgain
  exact small_component_of_certified_subset n S p hn hp hS hprimitive hcert

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

private theorem first_order_product (S : Finset ℕ) (x : ℕ→ℚ)
    (hx : ∀ q∈S, 0≤x q ∧ x q≤1) : 1-(∑ q∈S,x q) ≤ ∏ q∈S,(1-x q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hs (q) (hq : q∈S) := hx q (Finset.mem_insert_of_mem hq)
    have h0 := hx p (Finset.mem_insert_self p S)
    have hsum : 0≤∑ q∈S,x q := Finset.sum_nonneg fun q hq => (hs q hq).1
    rw [Finset.sum_insert hp,Finset.prod_insert hp]
    calc
      _ ≤ (1-x p)*(1-∑ q∈S,x q) := by nlinarith [mul_nonneg h0.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h0.2)

/-- Failure of the support-only product test forces the strict gap bounds
expected by the seven-prime eliminator, at canonical exponents. -/
theorem bounds_of_failed_support_test (S : Finset ℕ) (p : ℕ) (hp : p∈S)
    (hpr : ∀ q∈S, q.Prime) (hgain : 2*(∏ q∈S,(q-1))<S.prod id)
    (hfail : ¬supportProductObstruction S p) :
    let R := S.prod id
    let F := ∏ q∈S,(q-1)
    let E (q : ℕ) := (R:ℚ)/(firstComponentPower R q:ℕ)
    2*(R-2*F)<S.card-1+p ∧
    ((R-2*F:ℕ):ℚ) < (∑ q∈S,E q) + ((p-1:ℕ):ℚ)*E p := by
  classical
  let R := S.prod id
  let F := ∏ q∈S,(q-1)
  let W (q : ℕ) : ℚ := firstComponentPower R q
  let w (q : ℕ) : ℚ := if q=p then p else 1
  let x (q : ℕ) : ℚ := w q/W q
  let E (q : ℕ) : ℚ := R/W q
  have hFR : 2*F<R := hgain
  have hR : 0<R := Finset.prod_pos fun q hq => (hpr q hq).pos
  have hR' : (0:ℚ)<R := by exact_mod_cast hR
  have hd : (R:ℚ)*(∏ q∈S,(1-x q)) < 2*F := lt_of_not_ge hfail
  have hw (q : ℕ) : 0≤w q := by by_cases heq : q=p <;> simp [w,heq]
  have hW (q : ℕ) (hq : q∈S) : 2*(R:ℚ)≤W q := by
    dsimp only [W]
    exact_mod_cast (firstComponentPower_spec R q hR (hpr q hq).one_lt).1
  have hx (q : ℕ) (hq : q∈S) : 0≤x q ∧ x q≤1 := by
    have hpos : 0<W q := by linarith [hW q hq]
    refine ⟨div_nonneg (hw q) hpos.le,(div_le_one hpos).mpr ?_⟩
    have hqR : q≤R := Nat.le_of_dvd hR (Finset.dvd_prod_of_mem id hq)
    by_cases heq : q=p
    · subst q
      have hpR : (p:ℚ)≤R := by exact_mod_cast hqR
      simpa only [w,ite_eq_left rfl] using (show (p:ℚ)≤W p by linarith [hW p hq])
    · have hR1 : (1:ℚ)≤R := by exact_mod_cast hR
      simpa only [w,ite_eq_right heq] using (show (1:ℚ)≤W q by linarith [hW q hq])
  have hsmall := (mul_le_mul_of_nonneg_left (first_order_product S x hx) hR'.le).trans_lt hd
  have hweight : (∑ q∈S,w q) = ((S.card-1+p:ℕ):ℚ) := by
    rw [←Finset.sum_erase_add S w hp]
    have he : (∑ q∈S.erase p,w q) = ∑ _q∈S.erase p,(1:ℚ) :=
      Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.mem_erase.mp hq).1
    simp [he,w,Finset.card_erase_of_mem hp]
  have hsum : (∑ q∈S,x q) ≤ ((S.card-1+p:ℕ):ℚ)/(2*R) := by
    rw [←hweight,Finset.sum_div]
    exact Finset.sum_le_sum fun q hq => div_le_div_of_nonneg_left (hw q) (by positivity) (hW q hq)
  have hsum' := (le_div_iff₀ (by positivity : (0:ℚ)<2*R)).mp hsum
  have hfinal : (2:ℚ)*((R:ℚ)-2*F) < ((S.card-1+p:ℕ):ℚ) := by nlinarith
  have hΔ : ((R-2*F:ℕ):ℚ) = (R:ℚ)-2*F := by rw [Nat.cast_sub hFR.le]; push_cast; ring
  constructor
  · exact_mod_cast (show (2:ℚ)*((R-2*F:ℕ):ℚ) < ((S.card-1+p:ℕ):ℚ) by rw [hΔ]; exact hfinal)
  · have he : (R:ℚ)*(∑ q∈S.erase p,x q) = ∑ q∈S.erase p,E q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq => by
        simp [x,w,E,(Finset.mem_erase.mp hq).1,div_eq_mul_inv]
    have hsplit : (R:ℚ)*(∑ q∈S,x q) = (∑ q∈S,E q)+((p-1:ℕ):ℚ)*E p := by
      rw [←Finset.sum_erase_add S x hp,←Finset.sum_erase_add S E hp,mul_add,he]
      rw [Nat.cast_sub (hpr p hp).one_le,Nat.cast_one]
      simp [x,w,E]
      ring
    change ((R-2*F:ℕ):ℚ) < (∑ q∈S,E q)+((p-1:ℕ):ℚ)*E p
    rw [←hsplit,hΔ]
    linarith only [hsmall]

private theorem odd_support_prod (S : Finset ℕ) (hodd : ∀ q∈S, Odd q) : Odd (S.prod id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact (hodd p (Finset.mem_insert_self _ _)).mul (ih (fun q hq => hodd q (Finset.mem_insert_of_mem hq)))

/-- A verified seven-prime eliminator certifies every rising odd
seven-prime support containing three, independently of the full prime
factorization of any integer to which its certificate will be applied. -/
theorem seven_support_with_three_of_eliminator (elim : SevenEliminator) (S : Finset ℕ)
    (hcard : S.card=7) (h3 : 3∈S) (hpr : ∀ q∈S, q.Prime) (ho : ∀ q∈S, Odd q)
    (hgain : 2*(∏ q∈S,(q-1))<S.prod id) :
    ∃ p∈S, supportProductObstruction S p := by
  classical
  by_contra! hfail
  let f := S.orderEmbOfFin hcard
  have hf (i : Fin 7) : f i∈S := S.orderEmbOfFin_mem hcard i
  have hp (i : Fin 7) : (f i).Prime := hpr _ (hf i)
  have hzero : f 0=3 := by
    have hu : f 0≤3 := by
      calc f 0 = S.min' ⟨3,h3⟩ := Finset.orderEmbOfFin_zero hcard (by decide)
           _ ≤ 3 := Finset.min'_le _ 3 h3
    have hl := (hp 0).two_le
    obtain ⟨t,ht⟩ := ho _ (hf 0)
    omega
  let ps : List ℕ := [3,f 1,f 2,f 3,f 4,f 5,f 6]
  let R := 3 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6
  have hmem (x : ℕ) (hx : x∈ps) : x∈S := by
    simp [ps] at hx
    rcases hx with h|h|h|h|h|h|h <;> subst x <;>
      first | exact h3 | exact hf 1 | exact hf 2 | exact hf 3 | exact hf 4 | exact hf 5 | exact hf 6
  have hprod (u : ℕ→ℕ) : S.prod u = (ps.map u).prod := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [S.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 7,u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ,ps,hzero]
  have hsum (u : ℕ→ℚ) : S.sum u = (ps.map u).sum := by
    calc
      _ = (Finset.univ.image f).sum u := by rw [S.image_orderEmbOfFin_univ hcard]
      _ = ∑ i : Fin 7,u (f i) := Finset.sum_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.sum_univ_succ,ps,hzero]
  have hR : S.prod id=R := by simpa [ps,R,mul_assoc] using hprod id
  have hRpos : 0<R := by rw [←hR]; exact Finset.prod_pos fun q hq => (hpr q hq).pos
  have hF : 2*(∏ x∈S,(x-1)) =
      4*(f 1-1)*(f 2-1)*(f 3-1)*(f 4-1)*(f 5-1)*(f 6-1) := by
    rw [hprod]
    simp [ps]
    ring
  have hsmall := (bounds_of_failed_support_test S 3 h3 hpr hgain (hfail 3 h3)).1
  have hnotone := SevenFermat.gap_ne_one_of_three_mem S h3 hpr
  obtain ⟨v,hv⟩ := odd_support_prod S ho
  rw [hcard] at hsmall
  have hgap : S.prod id-2*(∏ x∈S,(x-1))=3 := by omega
  have hEq : R = 4*(f 1-1)*(f 2-1)*(f 3-1)*(f 4-1)*(f 5-1)*(f 6-1)+3 := by
    rw [←hR,←hF]
    omega
  let exp (q : ℕ) := Nat.log q (2*R-1)+1
  apply elim (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) exp
    (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6)
    (hzero ▸ f.strictMono (by decide : (0:Fin 7)<1))
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) (f.strictMono (by decide)) hEq
  · intro x hx
    have hm := hmem x hx
    have hSpos : 0<S.prod id := Finset.prod_pos fun q hq => (hpr q hq).pos
    have hqR : x≤R := by rw [←hR]; exact Nat.le_of_dvd hSpos (Finset.dvd_prod_of_mem id hm)
    have hl := Nat.log_pos (hpr x hm).one_lt (show x≤2*R-1 by omega)
    dsimp only [exp]
    omega
  · intro x hx
    exact (firstComponentPower_spec R x hRpos (hpr x (hmem x hx)).one_lt).1
  · intro p hp'
    have hm := hmem p hp'
    have h := (bounds_of_failed_support_test S p hm hpr hgain (hfail p hm)).2
    dsimp only at h
    rw [hgap,hsum] at h
    simpa only [hR,exp,firstComponentPower,Nat.cast_pow,Nat.cast_ofNat] using h

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical.SevenSupport

private theorem compare_seven (lo xs : List ℕ) (h : List.Forall₂ (fun a b => 0<a ∧ a≤b) lo xs) :
    (lo.map (·-1)).prod*xs.prod ≤ lo.prod*(xs.map (·-1)).prod := by
  induction h with
  | nil => simp
  | @cons a b ls rs hab _ ih =>
    have hb : 0<b := hab.1.trans_le hab.2
    have hs : (a-1)*b ≤ a*(b-1) := by zify [hab.1,hb]; nlinarith only [hab.2]
    simpa only [List.map_cons,List.prod_cons,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      using Nat.mul_le_mul hs ih

private theorem no_tail (xs : List ℕ) (g : ℕ) (hg : g=1 ∨ g=3 ∨ g=5) (hlen : xs.length=6)
    (hpr : ∀q∈xs,q.Prime) (ho : (5::xs).Pairwise (·<·)) (he : 5*xs.prod=8*(xs.map (·-1)).prod+g) :
    False := by
  have hr := EightWithoutThree.run_of_gap g 5 5 8 5 xs (by omega) (by omega) hlen hpr ho he
  rcases hg with rfl|rfl|rfl
  · exact Bool.noConfusion ((by decide +kernel : EightWithoutThree.run 1 5 8 5 5=false).symm.trans hr)
  · exact Bool.noConfusion ((by decide +kernel : EightWithoutThree.run 3 5 8 5 5=false).symm.trans hr)
  · exact Bool.noConfusion ((by decide +kernel : EightWithoutThree.run 5 5 8 5 5=false).symm.trans hr)

theorem no_small_gap_without_three (S : Finset ℕ) (hcard : S.card=7) (h3 : 3∉S)
    (hpr : ∀ q∈S,q.Prime) (ho : ∀ q∈S,Odd q) (hgain : 2*(∏ q∈S,(q-1))<S.prod id)
    (hshort : ∀ p∈S,2*(S.prod id-2*(∏ q∈S,(q-1)))<S.card-1+p) : False := by
  classical
  let f := S.orderEmbOfFin hcard
  have hf (i : Fin 7) : f i∈S := S.orderEmbOfFin_mem hcard i
  have hprime (i : Fin 7) := hpr _ (hf i)
  have hodd (i : Fin 7) := ho _ (hf i)
  have hj (i j : Fin 7) (hij : i<j) : f i+2≤f j := by
    have hlt := f.strictMono hij
    obtain ⟨a,ha⟩ := hodd i
    obtain ⟨b,hb⟩ := hodd j
    omega
  have h01 := hj 0 1 (by decide)
  have h12 := hj 1 2 (by decide)
  have h23 := hj 2 3 (by decide)
  have h34 := hj 3 4 (by decide)
  have h45 := hj 4 5 (by decide)
  have h56 := hj 5 6 (by decide)
  let ps : List ℕ := [f 1,f 2,f 3,f 4,f 5,f 6]
  let xs := f 0::ps
  have hprod (u : ℕ→ℕ) : S.prod u = (xs.map u).prod := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [S.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 7,u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ,xs,ps]
  have hR : S.prod id=xs.prod := by simpa using hprod id
  have hF := hprod (fun q => q-1)
  have hlarge : 2*(xs.map (·-1)).prod<xs.prod := by simpa only [hF,hR] using hgain
  have hf5 : f 0=5 := by
    by_contra neq
    obtain ⟨a,ha⟩ := hodd 0
    have hlu := (hprime 0).two_le
    have n3 : f 0≠3 := fun e => h3 (e ▸ hf 0)
    have l7 : 7≤f 0 := by omega
    let lo : List ℕ := [7,9,11,13,15,17,19]
    have hcmp := compare_seven lo xs (by simp [List.forall₂_cons,lo,xs,ps]; omega)
    have hnum : lo.prod≤2*(lo.map (·-1)).prod := by decide
    have hden : 0<(lo.map (·-1)).prod := by decide
    have hstrict := Nat.mul_lt_mul_of_pos_left hlarge hden
    have hend := Nat.mul_le_mul_right (xs.map (·-1)).prod hnum
    nlinarith only [hcmp,hstrict,hend]
  have hoddR : Odd xs.prod := by
    change Odd (f 0*(f 1*(f 2*(f 3*(f 4*(f 5*(f 6*1)))))))
    simpa only [mul_one] using (hodd 0).mul ((hodd 1).mul ((hodd 2).mul
      ((hodd 3).mul ((hodd 4).mul ((hodd 5).mul (hodd 6))))))
  let g := xs.prod-2*(xs.map (·-1)).prod
  have hbound := hshort (f 0) (hf 0)
  rw [hcard,hf5,hR,hF] at hbound
  have hg : g=1 ∨ g=3 ∨ g=5 := by
    obtain ⟨a,ha⟩ := hoddR
    dsimp only [g]
    omega
  have hEq : xs.prod=2*(xs.map (·-1)).prod+g := by dsimp only [g]; omega
  have he : 5*ps.prod=8*(ps.map (·-1)).prod+g := by
    simp only [xs,hf5,List.prod_cons,List.map_cons,show 5-1=4 by decide] at hEq
    nlinarith only [hEq]
  have hp (x : ℕ) (hx : x∈ps) : x.Prime := by
    simp [ps] at hx
    rcases hx with h|h|h|h|h|h <;> subst x <;>
      first | exact hprime 1 | exact hprime 2 | exact hprime 3 | exact hprime 4 |
        exact hprime 5 | exact hprime 6
  have hsort : (5::ps).Pairwise (·<·) := by simp [ps,List.pairwise_cons]; omega
  exact no_tail ps g hg rfl hp hsort he

end OddPerfectResearch.PrimitiveRadical.SevenSupport

namespace OddPerfectResearch.PrimitiveRadical

/-- A verified seven-prime eliminator certifies every rising seven-prime
support of odd primes. -/
theorem seven_support_certificate_of_eliminator (elim : SevenEliminator) (S : Finset ℕ)
    (hcard : S.card=7) (hpr : ∀q∈S,q.Prime) (ho : ∀q∈S,Odd q)
    (hg : 2*(∏q∈S,(q-1))<S.prod id) : ∃p∈S,supportProductObstruction S p := by
  by_cases h3 : 3∈S
  · exact seven_support_with_three_of_eliminator elim S hcard h3 hpr ho hg
  by_contra! hfail
  exact SevenSupport.no_small_gap_without_three S hcard h3 hpr ho hg
    (fun p hp => (bounds_of_failed_support_test S p hp hpr hg (hfail p hp)).1)

private theorem support_gain_mono (S T : Finset ℕ) (hST : S⊆T) (hp : ∀ q∈T, 0<q)
    (hg : 2*(∏ q∈S,(q-1)) < S.prod id) :
    2*(∏ q∈T,(q-1)) < T.prod id := by
  let U := T \ S
  have hU : 0<U.prod id := Finset.prod_pos fun q hq => hp q (Finset.mem_sdiff.mp hq).1
  have hsmall : (∏ q∈U,(q-1)) ≤ U.prod id :=
    Finset.prod_le_prod₀ (fun q _ => Nat.zero_le _) fun q _ => Nat.sub_le q 1
  have hunion : S ∪ U=T := Finset.union_sdiff_of_subset hST
  have hdis : Disjoint S U := Finset.disjoint_sdiff
  rw [←hunion,Finset.prod_union hdis,Finset.prod_union hdis]
  calc
    _ ≤ 2*((∏ q∈S,(q-1))*U.prod id) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hsmall)
    _ = (2*(∏ q∈S,(q-1)))*U.prod id := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hg hU

/-- A primitive nondeficient number has a small component when at most
seven of its prime factors already have limiting abundancy above two.
There is no restriction on the total number of prime factors. -/
theorem small_component_of_rising_subset_of_eliminator (elim : SevenEliminator)
    (n : ℕ) (hn : 0<n) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (S : Finset ℕ) (hS : S⊆n.primeFactors) (hcard : S.card≤7)
    (hg : 2*(∏ q∈S,(q-1))<S.prod id) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  rcases Nat.even_or_odd n with heven|hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_cases hle : n.primeFactors.card≤6
  · exact at_most_six_prime_case n hn hle hnd hprimitive
  obtain ⟨T,hST,hTn,hseven⟩ := Finset.exists_subsuperset_card_eq hS hcard
    (by omega : 7≤n.primeFactors.card)
  have hpr (q : ℕ) (hq : q∈T) := Nat.prime_of_mem_primeFactors (hTn hq)
  obtain ⟨p,hp,hcert⟩ := seven_support_certificate_of_eliminator elim T hseven hpr
    (fun _ hq => hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hTn hq)))
    (support_gain_mono S T hST (fun q hq => (hpr q hq).pos) hg)
  exact small_component_of_certified_subset n T p hn hp hTn hprimitive hcert

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

/-- An eight-prime counterexample must satisfy one of the two displayed
divisibility patterns. The first pattern also rules out eleven and thirteen. -/
theorem eight_counterexample_divisors (n : ℕ) (hn : 0<n) (hcard : n.primeFactors.card=8)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ p ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ p^(n.factorization p+1)) :
    (15∣n ∧ ¬7∣n ∧ ¬11∣n ∧ ¬13∣n) ∨ (21∣n ∧ ¬5∣n) := by
  have noWitness : ¬∃ q ∈ n.primeFactors, q^(n.factorization q+1)<2*n.primeFactors.prod id := by
    rintro ⟨q,hq,hlt⟩
    exact (not_lt_of_ge (hall q hq)) hlt
  have hdiv : 15∣n ∨ 21∣n := by
    by_contra! h
    exact noWitness (eight_prime_case_unless_fifteen_or_twentyone n hn hcard h.1 h.2 hnd hprimitive)
  have exclude (h3 : 3∣n) (h5 : 5∣n) (hsmall : 7∣n ∨ 11∣n ∨ 13∣n) : False :=
    noWitness (small_component_of_three_five_and_small_prime n hn h3 h5 hsmall hprimitive)
  rcases hdiv with h15|h21
  · have h3 := dvd_trans (by decide : 3∣15) h15
    have h5 := dvd_trans (by decide : 5∣15) h15
    exact Or.inl ⟨h15,fun h7 => exclude h3 h5 (Or.inl h7),
      fun h11 => exclude h3 h5 (Or.inr (Or.inl h11)),
      fun h13 => exclude h3 h5 (Or.inr (Or.inr h13))⟩
  · have h3 := dvd_trans (by decide : 3∣21) h21
    have h7 := dvd_trans (by decide : 7∣21) h21
    exact Or.inr ⟨h21,fun h5 => exclude h3 h5 (Or.inl h7)⟩

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

private theorem verifiedSevenEliminator : SevenEliminator :=
  seven_eliminator_of_coverage SevenPrefixAssembly.checked_of_mem

/-- Every set of seven odd primes of limiting abundancy above two satisfies
the finite product test for at least one of its members. -/
theorem seven_odd_support_certificate (S : Finset ℕ) (hcard : S.card=7)
    (hprime : ∀ q ∈ S, q.Prime) (hodd : ∀ q ∈ S, Odd q)
    (hgain : 2*(∏ q ∈ S, (q-1)) < S.prod id) :
    ∃ p ∈ S, supportProductObstruction S p :=
  seven_support_certificate_of_eliminator verifiedSevenEliminator S hcard hprime hodd hgain

/-- Seven odd prime divisors of limiting abundancy above two suffice when
all proper divisors are deficient. No abundancy hypothesis on `n` is needed. -/
theorem small_component_of_seven_odd_prime_subset (n : ℕ) (hn : 0<n) (S : Finset ℕ)
    (hcard : S.card=7) (hS : S⊆n.primeFactors) (hodd : ∀ q ∈ S, Odd q)
    (hgain : 2*(∏ q ∈ S, (q-1)) < S.prod id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  obtain ⟨p,hp,hcert⟩ := seven_odd_support_certificate S hcard
    (fun _ hq => Nat.prime_of_mem_primeFactors (hS hq)) hodd hgain
  exact small_component_of_certified_subset n S p hn hp hS hprimitive hcert

/-- A primitive nondeficient integer has a small component if some set of at
most seven of its prime factors has limiting abundancy above two. -/
theorem small_component_of_subset_card_le_seven (n : ℕ) (hn : 0<n)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (S : Finset ℕ) (hS : S⊆n.primeFactors) (hcard : S.card≤7)
    (hgain : 2*(∏ q ∈ S, (q-1)) < S.prod id) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id :=
  small_component_of_rising_subset_of_eliminator verifiedSevenEliminator n hn hnd hprimitive
    S hS hcard hgain

/-- In an eight-prime counterexample, the full support is inclusion-minimal
among subsets of limiting abundancy above two. -/
theorem eight_counterexample_minimal_support (n : ℕ) (hn : 0<n)
    (hcard : n.primeFactors.card=8) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ p ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ p^(n.factorization p+1)) :
    2*(∏ q ∈ n.primeFactors, (q-1)) < n.primeFactors.prod id ∧
      ∀ S : Finset ℕ, S ⊂ n.primeFactors → S.prod id ≤ 2*(∏ q ∈ S, (q-1)) := by
  have hnonempty : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := hnonempty
  refine ⟨nondeficient_radical_gap_pos n p hn hp hnd,?_⟩
  intro S hS
  by_contra! hgain
  have hlt := Finset.card_lt_card hS
  obtain ⟨q,hq,hsmall⟩ := small_component_of_subset_card_le_seven n hn hnd hprimitive S
    hS.subset (by omega) hgain
  exact (not_lt_of_ge (hall q hq)) hsmall

end OddPerfectResearch.PrimitiveRadical
