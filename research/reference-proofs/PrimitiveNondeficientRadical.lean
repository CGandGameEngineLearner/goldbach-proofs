import Mathlib

/-!
# Small prime-power components of primitive non-deficient numbers

The even case follows Zelinsky, JIS 29 (2026), Proposition 6. For odd numbers,
a hypothetical failure forces a short interval for an integer involving the
radical and its totient. We rule out the two candidate prime supports from the
finite enumeration through seven distinct prime factors. All cases with at most six distinct
prime factors are proved in Lean. The three- and four-prime cases also appear
in Zelinsky, Lemma 4.
-/


open scoped BigOperators

namespace OddPerfectResearch.PrimitiveRadical

private theorem sigma_two_pow (k : ℕ) :
    (2^k : ℕ).divisors.sum id + 1 = 2 * 2^k := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  change (∑ i ∈ Finset.range (k+1), 2^i) + 1 = 2 * 2^k
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      (∑ i ∈ Finset.range (k + 1 + 1), 2 ^ i) + 1 =
          ((∑ i ∈ Finset.range (k+1), 2^i) + 1) + 2^(k+1) := by
            rw [Finset.sum_range_succ]; omega
      _ = 2 * 2^k + 2^(k+1) := by rw [ih]
      _ = 2 * 2^(k+1) := by rw [pow_succ]; ring

/-- Zelinsky's Proposition 6. The proper divisor used throughout is
`2^(v₂(n)-1) * p`, including the case that the odd part of `n` is a prime. -/
theorem two_component_lt_radical (n : ℕ) (hn : 0 < n) (heven : 2 ∣ n)
    (hnd : 2 * n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2*d) :
    2^(n.factorization 2 + 1) < n.primeFactors.prod id := by
  classical
  let m := ordCompl[2] n
  have hmpos : 0 < m := Nat.ordCompl_pos 2 hn.ne'
  have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hprod : 2^(n.factorization 2) * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hvalpos : n.factorization 2 ≠ 0 := by
    intro h
    have hmn : m = n := by simpa [h] using hprod
    exact hm2 (hmn ▸ heven)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n.factorization 2 = k+1 :=
    ⟨n.factorization 2 - 1, by omega⟩
  have hmne : m ≠ 1 := by
    intro h
    have hnp : n = 2^(n.factorization 2) := by simpa [h] using hprod.symm
    have hS := sigma_two_pow (n.factorization 2)
    have hn' : 2*(2^(n.factorization 2)) ≤ (2^(n.factorization 2) : ℕ).divisors.sum id :=
      hnp ▸ hnd
    omega
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hmne
  have hne : 2 ≠ p := by
    intro h
    exact hm2 (h ▸ hpm)
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hne
  have htwice : (2^k*m)*2 = n := by
    rw [← hprod, hk, pow_succ]; ring
  have hxm : 2^k*p ≤ 2^k*m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hmpos hpm)
  have hx : 2^k*p ∣ n := by
    rw [← htwice]
    exact dvd_trans (Nat.mul_dvd_mul_left _ hpm) (dvd_mul_right _ _)
  have hproper : 2^k*p < n := by
    have : 0 < 2^k*m := Nat.mul_pos (by positivity) hmpos
    omega
  have hdef := hprimitive (2^k*p) hx hproper
  have hs_p : p.divisors.sum id = p + 1 := by
    simp [hp.divisors, hp.ne_one.symm, add_comm]
  have hs_x : (2^k*p).divisors.sum id = (2^k : ℕ).divisors.sum id * (p+1) := by
    calc
      _ = (2^k : ℕ).divisors.sum id * p.divisors.sum id := (hcop.pow_left k).sum_divisors_mul
      _ = _ := by rw [hs_p]
  rw [hs_x] at hdef
  have hsmall : 2^(k+1) ≤ p := by
    have hs : ((2^k : ℕ).divisors.sum id + 1) * (p+1) = 2 * 2^k * (p+1) :=
      congrArg (fun v : ℕ => v*(p+1)) (sigma_two_pow k)
    rw [pow_succ]
    nlinarith
  have hlt : 2^(k+1) < p := by
    refine lt_of_le_of_ne hsmall ?_
    intro heq
    have : 2 ∣ p := heq ▸ (dvd_pow_self 2 (by omega : k+1 ≠ 0))
    exact hne (((Nat.dvd_prime hp).1 this).resolve_left (by decide))
  have hpr : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, dvd_trans hpm (Nat.ordCompl_dvd n 2), hn.ne'⟩
  have h2r : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn.ne'⟩
  have hsub : ({2,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h2r
    · exact hpr
  have hd := Finset.prod_dvd_prod_of_subset {2,p} n.primeFactors id hsub
  have hrad : 2*p ≤ n.primeFactors.prod id := Nat.le_of_dvd
    (Finset.prod_pos (fun q hq => (Nat.mem_primeFactors.mp hq).1.pos))
    (by simpa [hne] using hd)
  calc
    2^(n.factorization 2 + 1) = 2 * 2^(k+1) := by rw [hk, pow_succ (2 : ℕ) (k+1), mul_comm]
    _ < 2*p := Nat.mul_lt_mul_of_pos_left hlt (by decide)
    _ ≤ n.primeFactors.prod id := hrad

/-- The existential conclusion in the frozen project target, for even inputs. -/
theorem even_case (n : ℕ) (hn : 0 < n) (heven : 2 ∣ n)
    (hnd : 2 * n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * n.primeFactors.prod id := by
  refine ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn.ne'⟩, ?_⟩
  have h := two_component_lt_radical n hn heven hnd hprimitive
  omega

end OddPerfectResearch.PrimitiveRadical

open scoped BigOperators

namespace OddPerfectResearch.PrimitiveRadical

private theorem one_sub_sum_le_prod_complements (S : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1) :
    1 - ∑ q ∈ S, x q ≤ ∏ q ∈ S, (1 - x q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS (q) (hq : q ∈ S) := hx q (Finset.mem_insert_of_mem hq)
    have hp' := hx p (Finset.mem_insert_self p S)
    have hsum : 0 ≤ ∑ q ∈ S, x q := Finset.sum_nonneg (fun q hq => (hS q hq).1)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      1 - (x p + ∑ q ∈ S, x q) ≤ (1-x p)*(1 - ∑ q ∈ S, x q) := by
        nlinarith [mul_nonneg hp'.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr hp'.2)

/-- A large-component counterexample on prime support `S` has a small positive gap
`R - 2*F`, where `R` and `F` are the products of the primes and their predecessors.
`habundant` and `hdeficient` are the normalized abundancy products at `n` and `n/p`.
The conclusion holds for every chosen `p ∈ S`, in particular for its least prime. -/
theorem gap_of_abundancy_products (S : Finset ℕ) (a : ℕ → ℕ) (p R F : ℕ)
    (hp : p ∈ S) (hR : 0 < R)
    (hcomponents : ∀ q ∈ S, 2*R ≤ q^(a q+1))
    (habundant : 2*(F:ℚ) ≤ R * ∏ q ∈ S, (1 - 1/(q:ℚ)^(a q+1)))
    (hdeficient : R * (∏ q ∈ S, (1 - (if q=p then (p:ℚ) else 1)/(q:ℚ)^(a q+1))) < 2*F) :
    2*F < R ∧ 2*(R-2*F) < S.card-1+p := by
  classical
  let T (q : ℕ) : ℚ := (q:ℚ)^(a q+1)
  let w (q : ℕ) : ℚ := if q=p then p else 1
  have hR' : (0:ℚ)<R := by exact_mod_cast hR
  have hT (q) (hq : q∈S) : 2*(R:ℚ) ≤ T q := by
    dsimp only [T]
    exact_mod_cast hcomponents q hq
  have hone (q) (hq : q∈S) : 1 < T q := by
    have : (1:ℚ) ≤ R := by exact_mod_cast hR
    linarith [hT q hq]
  have hprod : (∏ q ∈ S, (1 - 1/T q)) < 1 := by
    have h := Finset.prod_lt_prod_of_nonempty₀ (g := fun _ : ℕ => (1:ℚ))
      (f := fun q => 1-1/T q)
      (fun q hq => sub_pos.mpr ((div_lt_one ((by linarith [hone q hq]) : 0<T q)).mpr (hone q hq)))
      (fun q hq => sub_lt_self 1 (one_div_pos.mpr (by linarith [hone q hq])))
      (show S.Nonempty from ⟨p,hp⟩)
    simpa only [Finset.prod_const_one] using h
  have hFR' : 2*(F:ℚ)<R := by
    change 2*(F:ℚ) ≤ (R:ℚ)*(∏ q∈S, (1-1/T q)) at habundant
    simpa using habundant.trans_lt (mul_lt_mul_of_pos_left hprod hR')
  have hFR : 2*F<R := by exact_mod_cast hFR'
  have hw (q) : 0 ≤ w q := by by_cases h : q=p <;> simp [w,h]
  have hwT (q) (hq : q∈S) : w q ≤ T q := by
    by_cases eq : q=p
    · subst q
      have hpow : p ≤ p^(a p+1) := Nat.le_self_pow (by omega) p
      simpa only [w, ite_eq_left rfl, T] using (show (p:ℚ) ≤ (p:ℚ)^(a p+1) by exact_mod_cast hpow)
    · simp only [w, ite_eq_right eq]; exact (hone q hq).le
  let x (q : ℕ) := w q / T q
  have hx (q) (hq : q∈S) : 0 ≤ x q ∧ x q ≤ 1 := by
    have hq0 : 0<T q := by linarith [hone q hq]
    exact ⟨div_nonneg (hw q) hq0.le, (div_le_one hq0).mpr (hwT q hq)⟩
  have hweight : (∑ q ∈ S, w q) = ((S.card-1+p : ℕ):ℚ) := by
    rw [← Finset.sum_erase_add S w hp]
    have he : ∑ q ∈ S.erase p, w q = ∑ _q ∈ S.erase p, (1:ℚ) :=
      Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.mem_erase.mp hq).1
    simp [he, w, Finset.card_erase_of_mem hp]
  have hsum : (∑ q ∈ S, x q) ≤ ((S.card-1+p : ℕ):ℚ)/(2*R) := by
    rw [← hweight, Finset.sum_div]
    exact Finset.sum_le_sum fun q hq =>
      div_le_div_of_nonneg_left (hw q) (by positivity) (hT q hq)
  have hsmall : (R:ℚ) * (1-∑ q ∈ S, x q) < 2*F :=
    (mul_le_mul_of_nonneg_left (one_sub_sum_le_prod_complements S x hx) hR'.le).trans_lt hdeficient
  have hsum' := (le_div_iff₀ (by positivity : (0:ℚ)<2*R)).mp hsum
  have hfinal : (2:ℚ)*((R:ℚ)-2*F) < ((S.card-1+p:ℕ):ℚ) := by nlinarith
  refine ⟨hFR, ?_⟩
  exact_mod_cast (show (2:ℚ)*((R-2*F:ℕ):ℚ) < ((S.card-1+p:ℕ):ℚ) by
    simpa [Nat.cast_sub hFR.le] using hfinal)

private theorem normalised_factor (q e : ℕ) (hq : q.Prime) :
    ((q-1:ℕ):ℚ) * ((∑ i ∈ Finset.range (e+1), q^i : ℕ):ℚ) =
      (q:ℚ)^e * q * (1-1/(q:ℚ)^(e+1)) := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  calc
    _ = (q:ℚ)^(e+1)-1 := by
      simp only [Nat.cast_sub hq.one_le, Nat.cast_one, Nat.cast_sum, Nat.cast_pow]
      rw [mul_comm]
      exact geom_sum_mul (q:ℚ) (e+1)
    _ = _ := by rw [← pow_succ]; field_simp

example : (∏ q ∈ ({3, 5} : Finset ℕ), (q - 1)) = 8 := by decide

private theorem normalised_sigma (S : Finset ℕ) (e : ℕ → ℕ) (hpr : ∀ q ∈ S, q.Prime) :
    ((∏ q ∈ S, (q - 1) : ℕ):ℚ) * (((∏ q ∈ S, q^(e q)).divisors.sum id : ℕ):ℚ) =
      ((∏ q ∈ S, q^(e q) : ℕ):ℚ) * ((∏ q ∈ S, q : ℕ):ℚ) *
        ∏ q ∈ S, (1-1/(q:ℚ)^(e q+1)) := by
  have hs : (∏ q ∈ S, q^(e q)).divisors.sum id =
      ∏ q ∈ S, ∑ i ∈ Finset.range (e q+1), q^i := by
    change (∑ d ∈ (∏ q ∈ S, q^(e q)).divisors, d) = _
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_prod (fun q => q^(e q)) S]
    · exact Finset.prod_congr rfl fun q hq => ArithmeticFunction.sigma_one_apply_prime_pow (hpr q hq)
    · intro x hx y hy hxy
      exact ((Nat.coprime_primes (hpr x hx) (hpr y hy)).mpr hxy).pow _ _
  rw [hs, Nat.cast_prod (R := ℚ) (fun q : ℕ => q-1) S]
  simp only [Nat.cast_prod, Nat.cast_pow]
  calc
    _ = ∏ q ∈ S, ((q-1:ℕ):ℚ) * ((∑ i ∈ Finset.range (e q+1), q^i:ℕ):ℚ) :=
      Finset.prod_mul_distrib.symm
    _ = ∏ q ∈ S, (q:ℚ)^(e q) * q * (1-1/(q:ℚ)^(e q+1)) :=
      Finset.prod_congr rfl fun q hq => normalised_factor q (e q) (hpr q hq)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- Necessary integer gap for a counterexample to the full primitive-component
radical bound, directly from the hypotheses of the frozen project target. -/
theorem counterexample_gap (n p : ℕ) (hn : 0<n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ q ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ q^(n.factorization q+1)) :
    let R := n.primeFactors.prod id
    let F := ∏ q ∈ n.primeFactors, (q - 1)
    2*F < R ∧ 2*(R-2*F) < n.primeFactors.card-1+p := by
  classical
  let S := n.primeFactors
  let a (q : ℕ) := n.factorization q
  let b (q : ℕ) := if q=p then a q-1 else a q
  let R := ∏ q ∈ S, q
  let F := ∏ q ∈ S, (q - 1)
  have hpr (q) (hq : q∈S) := Nat.prime_of_mem_primeFactors hq
  have hpp := hpr p hp
  have ha : 0<a p := hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hb : b p+1 = a p := by simp [b]; omega
  have hprod : ∏ q ∈ S, q^(a q) = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  let m := ∏ q ∈ S, q^(b q)
  have hpm : m*p = n := by
    have he : (∏ q ∈ S.erase p, q^(b q)) = ∏ q ∈ S.erase p, q^(a q) :=
      Finset.prod_congr rfl fun q hq => by simp [b, (Finset.mem_erase.mp hq).1]
    calc
      m*p = ((∏ q ∈ S.erase p, q^(b q))*p^(b p))*p := by rw [Finset.prod_erase_mul _ _ hp]
      _ = (∏ q ∈ S.erase p, q^(a q))*p^(a p) := by rw [he, mul_assoc, ← pow_succ, hb]
      _ = n := (Finset.prod_erase_mul _ _ hp).trans hprod
  have hmpos : 0 < m := Finset.prod_pos fun q hq => pow_pos (hpr q hq).pos _
  have hproper : m < n := by
    calc m = m*1 := (Nat.mul_one m).symm
         _ < m*p := Nat.mul_lt_mul_of_pos_left hpp.one_lt hmpos
         _ = n := hpm
  have hdef := hprimitive m ⟨p,hpm.symm⟩ hproper
  have hF : 0<F := Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (hpr q hq).one_lt
  have hR : 0<R := Finset.prod_pos fun q hq => (hpr q hq).pos
  have hn' : 0<(n:ℚ) := by exact_mod_cast hn
  have hm' : 0<(m:ℚ) := by exact_mod_cast hmpos
  have hF' : 0<(F:ℚ) := by exact_mod_cast hF
  apply gap_of_abundancy_products S a p R F hp hR hall
  · have hsig := normalised_sigma S a hpr
    rw [hprod] at hsig
    change (F:ℚ)*(n.divisors.sum id:ℕ) = (n:ℚ)*R*(∏ q∈S, (1-1/(q:ℚ)^(a q+1))) at hsig
    have hnd' : 2*(n:ℚ) ≤ (n.divisors.sum id:ℕ) := by exact_mod_cast hnd
    have hineq := mul_le_mul_of_nonneg_left hnd' hF'.le
    rw [hsig] at hineq
    have hscaled : (n:ℚ)*(2*F) ≤ n*(R * (∏ q∈S, (1-1/(q:ℚ)^(a q+1)))) := by
      nlinarith only [hineq]
    exact le_of_not_gt fun hh => (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hh hn')
  · have hsig := normalised_sigma S b hpr
    have hlayer : (∏ q∈S, (1-1/(q:ℚ)^(b q+1))) =
        ∏ q∈S, (1-(if q=p then (p:ℚ) else 1)/(q:ℚ)^(a q+1)) := by
      apply Finset.prod_congr rfl
      intro q hq
      by_cases heq : q=p
      · subst q
        have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
        rw [hb, ite_eq_left rfl, pow_succ]
        field_simp
      · simp [b, heq]
    rw [hlayer] at hsig
    change (F:ℚ)*(m.divisors.sum id:ℕ) = (m:ℚ)*R*
      (∏ q∈S, (1-(if q=p then (p:ℚ) else 1)/(q:ℚ)^(a q+1))) at hsig
    have hdef' : (m.divisors.sum id:ℕ) < 2*(m:ℚ) := by exact_mod_cast hdef
    have hineq := mul_lt_mul_of_pos_left hdef' hF'
    rw [hsig] at hineq
    have hscaled : (m:ℚ)*(R*(∏ q∈S, (1-(if q=p then (p:ℚ) else 1)/(q:ℚ)^(a q+1)))) < m*(2*F) := by
      nlinarith only [hineq]
    exact lt_of_not_ge fun hh => (not_le_of_gt hscaled) (mul_le_mul_of_nonneg_left hh hm'.le)

/-- An odd number's positive radical gap is odd, as used in the integer sieve. -/
theorem odd_radical_gap (n : ℕ) (hodd : Odd n)
    (hgap : 2 * (∏ q ∈ n.primeFactors, (q - 1)) < n.primeFactors.prod id) :
    Odd (n.primeFactors.prod id - 2 * (∏ q ∈ n.primeFactors, (q - 1))) := by
  have hr : Odd (n.primeFactors.prod id) := hodd.of_dvd_nat (Nat.prod_primeFactors_dvd n)
  obtain ⟨r, hr⟩ := hr
  refine ⟨r - (∏ q ∈ n.primeFactors, (q - 1)), ?_⟩
  omega

end OddPerfectResearch.PrimitiveRadical

open scoped BigOperators

namespace OddPerfectResearch.PrimitiveRadical

/-- If even replacing all future primes by the smallest possible value does
not reach abundancy two, every completion of this prefix has nonpositive gap. -/
theorem prefix_cutoff (P F Q : ℕ) (T : Finset ℕ) (hQ : 2 ≤ Q)
    (hmin : ∀ q ∈ T, Q ≤ q)
    (hcut : P * Q ^ T.card ≤ 2 * F * (Q-1) ^ T.card) :
    P * (∏ q ∈ T, q) ≤ 2 * F * ∏ q ∈ T, (q-1) := by
  have hfactor (q) (hq : q ∈ T) : q*(Q-1) ≤ (q-1)*Q := by
    have hqQ := hmin q hq
    have hq1 : 1 ≤ q := by omega
    have hQ1 : 1 ≤ Q := by omega
    zify [hq1,hQ1]
    nlinarith
  have hh := Finset.prod_le_prod₀ (s := T) (f := fun q => q*(Q-1))
    (g := fun q => (q-1)*Q) (fun _ _ => Nat.zero_le _) hfactor
  simp only [Finset.prod_mul_distrib, Finset.prod_const] at hh
  apply Nat.le_of_mul_le_mul_right (c := (Q-1)^T.card) ?_ (pow_pos (by omega) _)
  calc
    P * (∏ q ∈ T, q) * (Q-1)^T.card = P * ((∏ q ∈ T, q) * (Q-1)^T.card) := by ring
    _ ≤ P * ((∏ q ∈ T, (q-1)) * Q^T.card) := Nat.mul_le_mul_left P hh
    _ = (P * Q^T.card) * ∏ q ∈ T, (q-1) := by ring
    _ ≤ (2*F*(Q-1)^T.card) * ∏ q ∈ T, (q-1) := Nat.mul_le_mul_right _ hcut
    _ = (2*F*(∏ q ∈ T, (q-1))) * (Q-1)^T.card := by ring

/-- The signed gap after adjoining one prime. In particular every positive
prefix gap stays positive and is at least the next prime when `D` is positive. -/
theorem adjoining_prime_gap (P D r : ℤ) :
    P*r - D*(r-1) = r*(P-D)+D := by ring

/-- A positive final gap smaller than the last prime forces the predecessor
gap to be negative whenever the predecessor products have different parity. -/
theorem predecessor_gap_negative (P D r g : ℤ) (hD : 0<D) (hr : 0<r)
    (hgr : g<r) (hne : P ≠ D) (hg : P*r-D*(r-1)=g) : P<D := by
  by_contra! h
  have hpred : D+1 ≤ P := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hpred) hr.le]

/-- All completions by two primes correspond exactly to positive-factor
pairs when `t*q-D` and `t*r-D` are positive. Here `t = D-P`. -/
theorem pair_completion_iff (P D q r g : ℤ) (hPD : P<D) :
    ((D-P)*q-D)*((D-P)*r-D) = D*P-(D-P)*g ↔ P*q*r-D*(q-1)*(r-1)=g := by
  constructor
  · intro h
    have hz : (D-P)*(P*q*r-D*(q-1)*(r-1)-g)=0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hPD.ne'))
  · intro h
    linear_combination -(D-P)*h

end OddPerfectResearch.PrimitiveRadical

open scoped BigOperators

namespace OddPerfectResearch.PrimitiveRadical.CandidateWitness

def components (S : Finset ℕ) (a : ℕ → ℕ) := ∏ q ∈ S, q^(a q)

def componentDivisorSums (S : Finset ℕ) (a : ℕ → ℕ) :=
  ∏ q ∈ S, ∑ i ∈ Finset.range (a q+1), q^i

/-- An abundant or perfect proper divisor, exhibited using only lower bounds
on the exponents, excludes the large-component alternative on this support. -/
theorem exclude_of_blocking_divisor (n : ℕ) (S : Finset ℕ) (a b : ℕ → ℕ)
    (hn : 0 < n) (hs : n.primeFactors = S)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hthreshold : ∀ q ∈ S, q^(a q) < 2*S.prod id)
    (hproper : components S a = components S b * 3)
    (habundant : 2*components S b ≤ componentDivisorSums S b) :
    ∃ q ∈ n.primeFactors, q^(n.factorization q+1) < 2*n.primeFactors.prod id := by
  classical
  by_contra! hall
  have hpr (q) (hq : q∈S) : q.Prime := Nat.prime_of_mem_primeFactors (hs ▸ hq)
  have ha (q) (hq : q∈S) : a q ≤ n.factorization q := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (hpr q hq).pos (Nat.succ_le_of_lt h)
    have hl := hall q (hs ▸ hq)
    rw [hs] at hl
    exact (not_lt_of_ge (hl.trans hu)) (hthreshold q hq)
  have hdiv : components S a ∣ n := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne', hs]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow q (ha q hq)
  have hbd : components S b ∣ n := (show components S b ∣ components S a from ⟨3,hproper⟩).trans hdiv
  have hpos : 0 < components S b := Finset.prod_pos fun q hq => pow_pos (hpr q hq).pos _
  have hle := Nat.le_of_dvd hn hdiv
  rw [hproper] at hle
  have hlt : components S b < n := by omega
  have hsum : (components S b).divisors.sum id = componentDivisorSums S b := by
    change (∑ d ∈ (∏ q ∈ S, q^(b q)).divisors, d) = _
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_prod (fun q => q^(b q)) S]
    · exact Finset.prod_congr rfl fun q hq => ArithmeticFunction.sigma_one_apply_prime_pow (hpr q hq)
    · intro x hx y hy hxy
      exact ((Nat.coprime_primes (hpr x hx) (hpr y hy)).mpr hxy).pow _ _
  exact (not_le_of_gt (hprimitive (components S b) hbd hlt)) (hsum ▸ habundant)

private def sixExponent : ℕ → ℕ
  | 3 => 32 | 5 => 21 | 17 => 12 | 257 => 6 | 117163 => 3 | 148727 => 2 | _ => 0

private def sevenExponent : ℕ → ℕ
  | 3 => 52 | 5 => 35 | 17 => 20 | 353 => 9 | 929 => 8 | 104499937 => 3 | 418600093 => 2 | _ => 0

private def removeThree (a : ℕ → ℕ) (q : ℕ) := if q=3 then a q-1 else a q

/-- The six-prime surviving radical has a nondeficient proper divisor if all
shifted components meet the counterexample threshold. -/
theorem six_prime_support (n : ℕ) (hn : 0<n)
    (hs : n.primeFactors = {3,5,17,257,117163,148727})
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ q ∈ n.primeFactors, q^(n.factorization q+1) < 2*n.primeFactors.prod id := by
  apply exclude_of_blocking_divisor n _ sixExponent (removeThree sixExponent) hn hs hprimitive
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · decide
  · decide

/-- The seven-prime surviving radical has the same explicit divisor obstruction. -/
theorem seven_prime_support (n : ℕ) (hn : 0<n)
    (hs : n.primeFactors = {3,5,17,353,929,104499937,418600093})
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ q ∈ n.primeFactors, q^(n.factorization q+1) < 2*n.primeFactors.prod id := by
  apply exclude_of_blocking_divisor n _ sevenExponent (removeThree sevenExponent) hn hs hprimitive
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · decide
  · decide

end OddPerfectResearch.PrimitiveRadical.CandidateWitness

/-! ## The complete case of five distinct prime factors -/

namespace OddPerfectResearch.PrimitiveRadical.Five

private def ratio (q : ℕ) : ℚ := q / ((q-1 : ℕ) : ℚ)

private theorem ratio_le {q r : ℕ} (hq : 2 ≤ q) (hr : q ≤ r) : ratio r ≤ ratio q := by
  have hq0 : (0 : ℚ) < (q-1 : ℕ) := by exact_mod_cast (show 0 < q-1 by omega)
  have hr0 : (0 : ℚ) < (r-1 : ℕ) := by exact_mod_cast (show 0 < r-1 by omega)
  apply (div_le_div_iff₀ hr0 hq0).mpr
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hr' : (q:ℚ) ≤ r := by exact_mod_cast hr
  nlinarith

private theorem cap {a b c d e : ℕ} (A B C D E : ℕ)
    (hbase : 2 ≤ A ∧ 2 ≤ B ∧ 2 ≤ C ∧ 2 ≤ D ∧ 2 ≤ E)
    (hbound : A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ D ≤ d ∧ E ≤ e)
    (hvalue : ratio A * ratio B * ratio C * ratio D * ratio E ≤ 2)
    (hactual : 2 < ratio a * ratio b * ratio c * ratio d * ratio e) : False := by
  obtain ⟨hA,hB,hC,hD,hE⟩ := hbase
  obtain ⟨ha,hb,hc,hd,he⟩ := hbound
  have hpos (q : ℕ) : 0 ≤ ratio q := by dsimp [ratio]; positivity
  have hAB := mul_le_mul (ratio_le hA ha) (ratio_le hB hb) (hpos b) (hpos A)
  have hAB0 := mul_nonneg (hpos A) (hpos B)
  have hABC := mul_le_mul hAB (ratio_le hC hc) (hpos c) hAB0
  have hABC0 := mul_nonneg hAB0 (hpos C)
  have hABCD := mul_le_mul hABC (ratio_le hD hd) (hpos d) hABC0
  exact (not_lt_of_ge hvalue) (hactual.trans_le
    (mul_le_mul hABCD (ratio_le hE he) (hpos e) (mul_nonneg hABC0 (hpos D))))

private def tailValue (b c d g : ℕ) : ℕ :=
  let P := 3*b*c
  let D := 4*(b-1)*(c-1)
  (D*(d-1)-g)/(D*(d-1)-P*d)

private def tailLimit (b c : ℕ) : ℕ :=
  let P := 3*b*c
  let D := 4*(b-1)*(c-1)
  2*D/(D-P)+1

private def passes (q : ℕ) : Prop := (3 ∣ q → q=3) ∧ (5 ∣ q → q=5) ∧ (13 ∣ q → q=13)

private instance (q : ℕ) : Decidable (passes q) := by unfold passes; infer_instance

private theorem passes_of_prime {q : ℕ} (hq : q.Prime) : passes q := by
  have h (p : ℕ) (hh : p≠1) (hd : p∣q) : q=p := ((Nat.dvd_prime hq).mp hd).resolve_left hh |>.symm
  exact ⟨h 3 (by decide), h 5 (by decide), h 13 (by decide)⟩

private def completes (b c d g : ℕ) : Prop :=
  let e := tailValue b c d g
  c<d ∧ d<e ∧ 3*b*c*d*e = 4*(b-1)*(c-1)*(d-1)*(e-1)+g ∧ passes d ∧ passes e

private instance (b c d g : ℕ) : Decidable (completes b c d g) := by unfold completes; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem finite_tails : ∀ b ∈ ([5,7,11] : List ℕ), ∀ c ∈ List.range 47,
    b<c → c.Prime → ∀ d ∈ List.range (tailLimit b c), ∀ g ∈ ([1,3] : List ℕ),
      ¬ completes b c d g := by
  intro b hb c hc hbc hcp
  have hc47 := List.mem_range.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> interval_cases c <;>
    first | omega | (exfalso; exact (by decide : ¬ Nat.Prime _) hcp) | decide +kernel

/-- The strict integer gap both bounds the penultimate prime and determines
the last one by division. -/
private theorem recover_tail (P D d e g : ℕ) (hg : 0 < g) (hgp : g<D*(d-1))
    (hd : 0 < d) (hde : d<e) (hgap : P*d*e = D*(d-1)*(e-1)+g) :
    D/(D-P) < d ∧ d < 2*D/(D-P)+1 ∧ e = (D*(d-1)-g)/(D*(d-1)-P*d) := by
  let m := D*(d-1)
  have hm : m+D = D*d := by
    change D*(d-1)+D=D*d
    calc _ = D*((d-1)+1) := by ring
         _ = _ := by rw [Nat.sub_add_cancel hd]
  have hepos : 0 < e := by omega
  have he1 : m*(e-1)+m = m*e := by
    calc _ = m*((e-1)+1) := by ring
         _ = _ := by rw [Nat.sub_add_cancel hepos]
  change P*d*e = m*(e-1)+g at hgap
  change g < m at hgp
  have hpm : P*d < m := by
    by_contra! h
    have hh := Nat.mul_le_mul_right e h
    omega
  let v := m-P*d
  have hv : 0 < v := Nat.sub_pos_of_lt hpm
  have hve : v*e=m-g := by dsimp [v]; rw [Nat.sub_mul]; omega
  have hPD : P < D := by
    by_contra! h
    have hh := Nat.mul_le_mul_right d h
    omega
  have hvD : v < D := by
    by_contra! h
    have hh := Nat.mul_le_mul_right d h
    have hi := Nat.mul_lt_mul_of_pos_left hde hv
    omega
  have hrel : (D-P)*d = v+D := by rw [Nat.sub_mul]; dsimp [v]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hPD)).mpr
    rw [Nat.mul_comm, hrel]
    omega
  · have hlt : d*(D-P) ≤ 2*D := by rw [Nat.mul_comm, hrel]; omega
    have := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hPD)).mpr hlt
    omega
  · change e = (m-g)/v
    rw [← hve, Nat.mul_div_cancel_left e hv]

private theorem first_two_odd_gap {x y : ℕ} (hx : Odd x) (hy : Odd y) (h : x<y) : x+2≤y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  omega

private theorem possible_second {b : ℕ} (hp : b.Prime) (hb : 3<b) (hB : b<13) :
    b ∈ ([5,7,11] : List ℕ) := by
  interval_cases b <;> first | decide | norm_num at hp

private theorem impossible_five (a b c d e : ℕ)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pe : e.Prime)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d) (oe : Odd e)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e)
    (excess : 2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)) < a*b*c*d*e)
    (small : 2*(a*b*c*d*e - 2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1))) < 4+a)
    (oddGap : Odd (a*b*c*d*e - 2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)))) : False := by
  have ha := Nat.sub_pos_of_lt pa.one_lt
  have hb := Nat.sub_pos_of_lt pb.one_lt
  have hc := Nat.sub_pos_of_lt pc.one_lt
  have hd := Nat.sub_pos_of_lt pd.one_lt
  have he := Nat.sub_pos_of_lt pe.one_lt
  have hactual : 2 < ratio a * ratio b * ratio c * ratio d * ratio e := by
    simp only [ratio, div_mul_div_comm]
    apply (lt_div_iff₀ (by positivity)).mpr
    exact_mod_cast excess
  have hab := first_two_odd_gap oa ob ab
  have hbc := first_two_odd_gap ob oc bc
  have hcd := first_two_odd_gap oc od cd
  have hde := first_two_odd_gap od oe de
  have h3 : a=3 := by
    by_contra h
    have h5 : 5≤a := by
      have h2 := pa.two_le
      obtain ⟨i,hi⟩ := oa
      omega
    exact cap 5 7 9 11 13 (by decide) (by omega) (by norm_num [ratio]) hactual
  subst a
  have hb13 : b<13 := by
    by_contra! h
    exact cap 3 13 15 17 19 (by decide) (by omega) (by norm_num [ratio]) hactual
  have hc47 : c<47 := by
    by_contra! h
    exact cap 3 5 47 49 51 (by decide) (by omega) (by norm_num [ratio]) hactual
  let g := 3*b*c*d*e - 2*((3-1)*(b-1)*(c-1)*(d-1)*(e-1))
  have hg : 0 < g := Nat.sub_pos_of_lt excess
  change 2*g < 4+3 at small
  change Odd g at oddGap
  have hg3 : g≤3 := by omega
  have hglist : g ∈ ([1,3] : List ℕ) := by
    obtain ⟨t,ht⟩ := oddGap
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hm : g < 4*(b-1)*(c-1)*(d-1) := by
    have hpos : 0 < (b-1)*(c-1)*(d-1) := by positivity
    nlinarith only [hg3,hpos]
  have hgap : 3*b*c*d*e = 4*(b-1)*(c-1)*(d-1)*(e-1)+g := by
    have htotal := Nat.sub_add_cancel excess.le
    change g + 2*((3-1)*(b-1)*(c-1)*(d-1)*(e-1)) = _ at htotal
    rw [← htotal]
    norm_num
    ring
  obtain ⟨_,hdBound,heq⟩ := recover_tail (3*b*c) (4*(b-1)*(c-1)) d e g hg hm pd.pos de hgap
  have hcomp : completes b c d g := by
    change c<d ∧ d<tailValue b c d g ∧ _
    change e = tailValue b c d g at heq
    rw [←heq]
    exact ⟨cd,de,hgap,passes_of_prime pd,passes_of_prime pe⟩
  exact finite_tails b (possible_second pb ab hb13) c (List.mem_range.mpr hc47) bc pc d
    (List.mem_range.mpr hdBound) g hglist hcomp

/-- Every primitive nondeficient number with five distinct prime factors has
a shifted prime-power component strictly below twice its radical. -/
theorem five_prime_case (n : ℕ) (hn : 0 < n) (hcard : n.primeFactors.card = 5)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  rcases Nat.even_or_odd n with heven | hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_contra! hall
  let f := n.primeFactors.orderEmbOfFin hcard
  have hf (i : Fin 5) : f i ∈ n.primeFactors := n.primeFactors.orderEmbOfFin_mem hcard i
  have hp (i : Fin 5) : (f i).Prime := Nat.prime_of_mem_primeFactors (hf i)
  have ho (i : Fin 5) : Odd (f i) := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hf i))
  have hprod (u : ℕ → ℕ) : n.primeFactors.prod u =
      u (f 0) * u (f 1) * u (f 2) * u (f 3) * u (f 4) := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [n.primeFactors.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 5, u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ, mul_assoc]
  have hR := hprod id
  have hF := hprod (fun q => q-1)
  obtain ⟨hgap,hbound⟩ := counterexample_gap n (f 0) hn (hf 0) hnd hprimitive hall
  have hoddgap := odd_radical_gap n hodd hgap
  rw [hR,hF] at hgap hbound hoddgap
  rw [hcard] at hbound
  exact impossible_five (f 0) (f 1) (f 2) (f 3) (f 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
    (ho 0) (ho 1) (ho 2) (ho 3) (ho 4) (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) (f.strictMono (by decide)) hgap hbound hoddgap

end OddPerfectResearch.PrimitiveRadical.Five

namespace OddPerfectResearch.PrimitiveRadical.SixBounds

/-- A positive gap smaller than the prefix denominator forces a deficient prefix. -/
theorem prefix_below_limit (P D d e f g : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hsmall : g < D) (heq : P*d*e*f = D*(d-1)*(e-1)*(f-1)+g) : P<D := by
  by_contra! h
  have h1 : (d-1)*(e-1)*(f-1) < d*e*f := by
    have h2 := Nat.mul_le_mul (Nat.sub_le d 1) (Nat.sub_le e 1)
    calc
      _ ≤ d*e*(f-1) := Nat.mul_le_mul_right _ h2
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hd he)
  have h2 := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h1)
  have h3 := Nat.mul_le_mul_right (d*e*f) h
  nlinarith only [h2,h3,heq,hsmall]

/-- The three remaining factors bound the next prime by cubing the ratio estimate. -/
theorem upper_from_three (P D d : ℕ) (hPD : P<D) (hd : 0 < d)
    (hgain : D*(d-1)^3<P*d^3) : d < 3*D/(D-P)+1 := by
  have hh : d*(D-P)≤3*D := by
    by_contra! h
    have hm := Nat.mul_le_mul_right (d^2) h.le
    zify [hPD.le, hd] at hm hgain
    have hnn : (0:ℤ) ≤ (D:ℤ)*((d:ℤ)-1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1≤d by omega)))
    nlinarith
  have := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hPD)).mpr hh
  omega

open Five (ratio ratio_le)

theorem product_mono {a b c d e f A B C D E F : ℕ}
    (hbase : 2≤A ∧ 2≤B ∧ 2≤C ∧ 2≤D ∧ 2≤E ∧ 2≤F)
    (hbound : A≤a ∧ B≤b ∧ C≤c ∧ D≤d ∧ E≤e ∧ F≤f) :
    ratio a*ratio b*ratio c*ratio d*ratio e*ratio f ≤ ratio A*ratio B*ratio C*ratio D*ratio E*ratio F := by
  obtain ⟨hA,hB,hC,hD,hE,hF⟩ := hbase
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hbound
  have hpos (q : ℕ) : 0 ≤ ratio q := by dsimp [ratio]; positivity
  have hab := mul_le_mul (ratio_le hA ha) (ratio_le hB hb) (hpos b) (hpos A)
  have hAB0 := mul_nonneg (hpos A) (hpos B)
  have habc := mul_le_mul hab (ratio_le hC hc) (hpos c) hAB0
  have hABC0 := mul_nonneg hAB0 (hpos C)
  have habcd := mul_le_mul habc (ratio_le hD hd) (hpos d) hABC0
  have hABCD0 := mul_nonneg hABC0 (hpos D)
  have habcde := mul_le_mul habcd (ratio_le hE he) (hpos e) hABCD0
  exact mul_le_mul habcde (ratio_le hF hf) (hpos f) (mul_nonneg hABCD0 (hpos E))

theorem ratio_iff (a b c d e f : ℕ) (hmin : 2≤a ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ 2≤e ∧ 2≤f) :
    (2 < ratio a*ratio b*ratio c*ratio d*ratio e*ratio f) ↔
    2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)) < a*b*c*d*e*f := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hmin
  have hpos (q : ℕ) (h : 2≤q) : (0:ℚ) < (q-1:ℕ) := by exact_mod_cast (show 0<q-1 by omega)
  have h1 := hpos a ha; have h2 := hpos b hb; have h3 := hpos c hc
  have h4 := hpos d hd; have h5 := hpos e he; have h6 := hpos f hf
  simp only [ratio, div_mul_div_comm]
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

end OddPerfectResearch.PrimitiveRadical.SixBounds

namespace OddPerfectResearch.PrimitiveRadical.SixFinite

/-- Conjunction over a block of length `2^k` beginning at `lo`. -/
def allBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | k+1, lo => allBlock f k lo && allBlock f k (lo+2^k)

theorem allBlock_sound (f : ℕ → Bool) (k lo x : ℕ) (h : allBlock f k lo = true)
    (hlo : lo ≤ x) (hhi : x < lo+2^k) : f x = true := by
  induction k generalizing lo with
  | zero =>
    have hx : x=lo := by simp only [pow_zero] at hhi; omega
    simpa only [allBlock,hx] using h
  | succ k ih =>
    simp only [allBlock, Bool.and_eq_true] at h
    by_cases left : x < lo+2^k
    · exact ih lo h.1 hlo left
    · apply ih (lo+2^k) h.2 (by omega)
      rw [pow_succ] at hhi
      omega

private def passesDivisors (allowed : List ℕ) (x : ℕ) : Bool :=
  allowed.all fun p => decide (¬ p ∣ x ∨ x = p)

private theorem passesDivisors_of_prime {allowed : List ℕ} (hlist : 1 ∉ allowed)
    {x : ℕ} (hx : x.Prime) : passesDivisors allowed x = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  by_cases h : p ∣ x
  · exact Or.inr (((Nat.dvd_prime hx).mp h).resolve_left fun heq => hlist (heq ▸ hp)).symm
  · exact Or.inl h

def passes := passesDivisors [3,5,7,29,233,9241]

theorem passes_of_prime {x : ℕ} (hx : x.Prime) : passes x = true :=
  passesDivisors_of_prime (by decide) hx

def expected (b c d e f : ℕ) : Prop := b=5 ∧ c=17 ∧ d=257 ∧ e=117163 ∧ f=148727

instance (b c d e f : ℕ) : Decidable (expected b c d e f) := by unfold expected; infer_instance

def tailOne (b c d P D e g : ℕ) : Bool :=
  let m := D*(e-1)
  let v := m-P*e
  let f := (m-g)/v
  if d<e ∧ e<f ∧ P*e*f=m*(f-1)+g then
    if passes e && passes f then decide (expected b c d e f) else true
  else true

def tailRow (b c d : ℕ) (e : ℕ) : Bool :=
  let P := 3*b*c*d
  let D := 4*(b-1)*(c-1)*(d-1)
  if passes e then tailOne b c d P D e 1 && tailOne b c d P D e 3 else true

def primeFilter := passesDivisors [2,3,5,7,11,13,17,19,23]

theorem primeFilter_of_prime {q : ℕ} (hq : q.Prime) : primeFilter q = true :=
  passesDivisors_of_prime (by decide) hq

def thirdLimit (b c : ℕ) : ℕ :=
  let P := 3*b*c
  let D := 4*(b-1)*(c-1)
  3*D/(D-P)+1

def penultimateLimit (b c d : ℕ) : ℕ :=
  let P := 3*b*c*d
  let D := 4*(b-1)*(c-1)*(d-1)
  2*D/(D-P)+1

theorem expected_of_row (b c d e f g : ℕ) (hrow : tailRow b c d e=true)
    (hg : g=1 ∨ g=3) (hde : d<e) (hef : e<f) (pe : e.Prime) (pf : f.Prime)
    (hgap : 3*b*c*d*e*f = 4*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)+g)
    (hf : f=(4*(b-1)*(c-1)*(d-1)*(e-1)-g)/
      (4*(b-1)*(c-1)*(d-1)*(e-1)-3*b*c*d*e)) : expected b c d e f := by
  have hone : tailOne b c d (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) e g = true := by
    simp only [tailRow, passes_of_prime pe, ite_true, Bool.and_eq_true] at hrow
    obtain ⟨h1,h3⟩ := hrow
    rcases hg with rfl | rfl
    · exact h1
    · exact h3
  unfold tailOne at hone
  dsimp only at hone
  rw [←hf] at hone
  simpa [hde,hef,hgap,passes_of_prime pe,passes_of_prime pf] using hone

def lowerCut (b c d : ℕ) : ℕ :=
  let P := 3*b*c*d
  let D := 4*(b-1)*(c-1)*(d-1)
  D/(D-P)

/-- Number of odd indices retained between the lower and upper bounds on the fifth prime. -/
def width (b c d : ℕ) :=
  penultimateLimit b c d / 2 + 1 - lowerCut b c d / 2

def indexedRow (b c d i : ℕ) := if i < width b c d then
  tailRow b c d (2*(lowerCut b c d/2+i)+1) else true

def covers (b c d : ℕ) :=
  allBlock (indexedRow b c d) (Nat.log 2 (width b c d)+1) 0

theorem row_of_cover {b c d e : ℕ} (h : covers b c d = true) (heodd : Odd e)
    (hlo : lowerCut b c d < e) (hhi : e < penultimateLimit b c d) : tailRow b c d e=true := by
  obtain ⟨j,hj⟩ := heodd
  let i := j-lowerCut b c d/2
  have hwidth : i < width b c d := by dsimp [i,width]; omega
  have hhi' := Nat.lt_pow_succ_log_self (by decide : 1<2) (width b c d)
  have hres := allBlock_sound _ _ 0 i h (Nat.zero_le _) (by omega)
  have heq : 2*(lowerCut b c d/2+i)+1=e := by dsimp [i]; omega
  simpa only [indexedRow, ite_eq_left hwidth, heq] using hres

theorem join {f : ℕ → Bool} {k lo : ℕ} (hl : allBlock f k lo = true)
    (hr : allBlock f k (lo+2^k) = true) : allBlock f (k+1) lo = true := by
  simp only [allBlock,hl,hr,Bool.true_and]

structure Certified where
  b : ℕ
  c : ℕ
  d : ℕ
  checked : covers b c d = true

def Certified.key (r : Certified) := (r.b,r.c,r.d)

/-- Every ordered prefix that satisfies the proved cutoffs and these necessary prime tests. -/
def prefixes :=
  ([5,7,11,13] : List ℕ).flatMap fun b =>
    ((List.range 61).filter fun c => b<c && primeFilter c).flatMap fun c =>
      ((List.range (thirdLimit b c)).filter fun d =>
        c<d && primeFilter d && d+1<penultimateLimit b c d).map fun d => (b,c,d)

theorem mem_prefixes {b c d e : ℕ} (hb : b ∈ ([5,7,11,13] : List ℕ)) (hc : c<61)
    (hbc : b<c) (hcd : c<d) (hde : d<e) (pc : c.Prime) (pd : d.Prime)
    (hd : d<thirdLimit b c) (he : e<penultimateLimit b c d) : (b,c,d) ∈ prefixes := by
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,List.mem_flatMap.mpr ⟨c,?_,List.mem_map.mpr ⟨d,?_,rfl⟩⟩⟩
  · simp [hc,hbc,primeFilter_of_prime pc]
  · have hd' : d+1<penultimateLimit b c d := by omega
    simp [hd,hcd,hd',primeFilter_of_prime pd]

theorem row_from_table (table : List Certified) (complete : prefixes = table.map Certified.key)
    (b c d e : ℕ) (hb : b ∈ ([5,7,11,13] : List ℕ)) (hc : c<61)
    (hbc : b<c) (hcd : c<d) (hde : d<e) (pc : c.Prime) (pd : d.Prime) (oe : Odd e)
    (hd : d<thirdLimit b c) (hlo : lowerCut b c d<e) (he : e<penultimateLimit b c d) :
    tailRow b c d e=true := by
  have hin := mem_prefixes hb hc hbc hcd hde pc pd hd he
  rw [complete] at hin
  obtain ⟨⟨B,C,D,hcover⟩,_,hkey⟩ := List.mem_map.mp hin
  have hvals : B=b ∧ C=c ∧ D=d := by simpa [Certified.key] using hkey
  obtain ⟨rfl,rfl,rfl⟩ := hvals
  exact row_of_cover hcover oe hlo he

end OddPerfectResearch.PrimitiveRadical.SixFinite

namespace OddPerfectResearch.PrimitiveRadical.SixCertificates

open SixFinite

private theorem subdivide {f : ℕ → Bool} {k lo : ℕ} (_ : 8<k)
    (hl : allBlock f (k-1) lo = true) (hr : allBlock f (k-1) (lo+2^(k-1)) = true) :
    allBlock f k lo = true := by
  cases k with
  | zero => omega
  | succ k => exact SixFinite.join hl hr

private theorem bounded {f : ℕ → Bool} {k lo : ℕ} (_ : k≤8) (h : allBlock f k lo = true) :
    allBlock f k lo = true := h

/- The kernel reduces at most 256 fifth-prime indices in each leaf.
The bounds in the two tactics ensure a failed subdivision cannot fall back
to reducing the entire block. Each leaf has its own opaque proof. -/
local syntax "certify_block" : tactic
local macro_rules
  | `(tactic| certify_block) => `(tactic|
    first
    | (apply subdivide (by decide +kernel) <;> as_aux_lemma => certify_block)
    | (apply bounded (by decide +kernel); decide +kernel))


local macro "verified" b:num c:num d:num : term =>
  `(Certified.mk $b $c $d (by as_aux_lemma => unfold covers; certify_block))

set_option maxHeartbeats 2000000

private def rows_5_17_0 : List Certified :=
  [verified 5 17 257, verified 5 17 263, verified 5 17 269,
   verified 5 17 271, verified 5 17 277, verified 5 17 281]

private def rows_5_17_1 : List Certified :=
  [verified 5 17 283, verified 5 17 293, verified 5 17 307,
   verified 5 17 311, verified 5 17 313, verified 5 17 317]

private def rows_5_17_2 : List Certified :=
  [verified 5 17 331, verified 5 17 337, verified 5 17 347,
   verified 5 17 349, verified 5 17 353, verified 5 17 359]

private def rows_5_17_3 : List Certified :=
  [verified 5 17 367, verified 5 17 373, verified 5 17 379,
   verified 5 17 383, verified 5 17 389, verified 5 17 397]

private def rows_5_17_4 : List Certified :=
  [verified 5 17 401, verified 5 17 409, verified 5 17 419,
   verified 5 17 421, verified 5 17 431, verified 5 17 433]

private def rows_5_17_5 : List Certified :=
  [verified 5 17 439, verified 5 17 443, verified 5 17 449,
   verified 5 17 457, verified 5 17 461, verified 5 17 463]

private def rows_5_17_6 : List Certified :=
  [verified 5 17 467, verified 5 17 479, verified 5 17 487,
   verified 5 17 491, verified 5 17 499, verified 5 17 503]

private def rows_5_17_7 : List Certified :=
  [verified 5 17 509, verified 5 17 521, verified 5 17 523,
   verified 5 17 541, verified 5 17 547, verified 5 17 557]

private def rows_5_17_8 : List Certified :=
  [verified 5 17 563, verified 5 17 569, verified 5 17 571,
   verified 5 17 577, verified 5 17 587, verified 5 17 593]

private def rows_5_17_9 : List Certified :=
  [verified 5 17 599, verified 5 17 601, verified 5 17 607,
   verified 5 17 613, verified 5 17 617, verified 5 17 619]

private def rows_5_17_10 : List Certified :=
  [verified 5 17 631, verified 5 17 641, verified 5 17 643,
   verified 5 17 647, verified 5 17 653, verified 5 17 659]

private def rows_5_17_11 : List Certified :=
  [verified 5 17 661, verified 5 17 673, verified 5 17 677,
   verified 5 17 683, verified 5 17 691, verified 5 17 701]

private def rows_5_17_12 : List Certified :=
  [verified 5 17 709, verified 5 17 719, verified 5 17 727,
   verified 5 17 733, verified 5 17 739, verified 5 17 743]

private def rows_5_17_13 : List Certified :=
  [verified 5 17 751, verified 5 17 757, verified 5 17 761]

private def rows_5_19_0 : List Certified :=
  [verified 5 19 97, verified 5 19 101, verified 5 19 103,
   verified 5 19 107, verified 5 19 109, verified 5 19 113]

private def rows_5_19_1 : List Certified :=
  [verified 5 19 127, verified 5 19 131, verified 5 19 137,
   verified 5 19 139, verified 5 19 149, verified 5 19 151]

private def rows_5_19_2 : List Certified :=
  [verified 5 19 157, verified 5 19 163, verified 5 19 167,
   verified 5 19 173, verified 5 19 179, verified 5 19 181]

private def rows_5_19_3 : List Certified :=
  [verified 5 19 191, verified 5 19 193, verified 5 19 197,
   verified 5 19 199, verified 5 19 211, verified 5 19 223]

private def rows_5_19_4 : List Certified :=
  [verified 5 19 227, verified 5 19 229, verified 5 19 233,
   verified 5 19 239, verified 5 19 241, verified 5 19 251]

private def rows_5_19_5 : List Certified :=
  [verified 5 19 257, verified 5 19 263, verified 5 19 269,
   verified 5 19 271, verified 5 19 277, verified 5 19 281]

private def rows_5_19_6 : List Certified :=
  [verified 5 19 283]

private def rows_5_23_0 : List Certified :=
  [verified 5 23 53, verified 5 23 59, verified 5 23 61,
   verified 5 23 67, verified 5 23 71, verified 5 23 73]

private def rows_5_23_1 : List Certified :=
  [verified 5 23 79, verified 5 23 83, verified 5 23 89,
   verified 5 23 97, verified 5 23 101, verified 5 23 103]

private def rows_5_23_2 : List Certified :=
  [verified 5 23 107, verified 5 23 109, verified 5 23 113,
   verified 5 23 127, verified 5 23 131, verified 5 23 137]

private def rows_5_23_3 : List Certified :=
  [verified 5 23 139, verified 5 23 149]

private def rows_5_29_0 : List Certified :=
  [verified 5 29 37, verified 5 29 41, verified 5 29 43,
   verified 5 29 47, verified 5 29 53, verified 5 29 59]

private def rows_5_29_1 : List Certified :=
  [verified 5 29 61, verified 5 29 67, verified 5 29 71,
   verified 5 29 73, verified 5 29 79, verified 5 29 83]

private def rows_5_29_2 : List Certified :=
  [verified 5 29 89, verified 5 29 97, verified 5 29 101]

private def rows_5_31_0 : List Certified :=
  [verified 5 31 37, verified 5 31 41, verified 5 31 43,
   verified 5 31 47, verified 5 31 53, verified 5 31 59]

private def rows_5_31_1 : List Certified :=
  [verified 5 31 61, verified 5 31 67, verified 5 31 71,
   verified 5 31 73, verified 5 31 79, verified 5 31 83]

private def rows_5_31_2 : List Certified :=
  [verified 5 31 89]

private def rows_5_37_0 : List Certified :=
  [verified 5 37 41, verified 5 37 43, verified 5 37 47,
   verified 5 37 53, verified 5 37 59, verified 5 37 61]

private def rows_5_37_1 : List Certified :=
  [verified 5 37 67, verified 5 37 71, verified 5 37 73,
   verified 5 37 79]

private def rows_5_41_0 : List Certified :=
  [verified 5 41 43, verified 5 41 47, verified 5 41 53,
   verified 5 41 59, verified 5 41 61, verified 5 41 67]

private def rows_5_41_1 : List Certified :=
  [verified 5 41 71, verified 5 41 73]

private def rows_5_43_0 : List Certified :=
  [verified 5 43 47, verified 5 43 53, verified 5 43 59,
   verified 5 43 61, verified 5 43 67, verified 5 43 71]

private def rows_5_43_1 : List Certified :=
  [verified 5 43 73]

private def rows_5_47_0 : List Certified :=
  [verified 5 47 53, verified 5 47 59, verified 5 47 61,
   verified 5 47 67]

private def rows_5_53_0 : List Certified :=
  [verified 5 53 59, verified 5 53 61]

private def rows_5_59_0 : List Certified :=
  [verified 5 59 61]

private def rows_7_11_0 : List Certified :=
  [verified 7 11 29, verified 7 11 31, verified 7 11 37,
   verified 7 11 41, verified 7 11 43, verified 7 11 47]

private def rows_7_11_1 : List Certified :=
  [verified 7 11 53, verified 7 11 59, verified 7 11 61,
   verified 7 11 67, verified 7 11 71, verified 7 11 73]

private def rows_7_13_0 : List Certified :=
  [verified 7 13 23, verified 7 13 29, verified 7 13 31,
   verified 7 13 37, verified 7 13 41, verified 7 13 43]

private def rows_7_13_1 : List Certified :=
  [verified 7 13 47, verified 7 13 53]

private def rows_7_17_0 : List Certified :=
  [verified 7 17 19, verified 7 17 23, verified 7 17 29,
   verified 7 17 31, verified 7 17 37, verified 7 17 41]

private def rows_7_19_0 : List Certified :=
  [verified 7 19 23, verified 7 19 29, verified 7 19 31,
   verified 7 19 37]

private def rows_7_23_0 : List Certified :=
  [verified 7 23 29, verified 7 23 31]

private def rows_11_13_0 : List Certified :=
  [verified 11 13 17, verified 11 13 19, verified 11 13 23]

private def rows_11_17_0 : List Certified :=
  [verified 11 17 19]

private def rows_13_17_0 : List Certified :=
  [verified 13 17 19]

def table : List Certified :=
  rows_5_17_0 ++ rows_5_17_1 ++ rows_5_17_2 ++ rows_5_17_3 ++ rows_5_17_4 ++ rows_5_17_5 ++
    rows_5_17_6 ++ rows_5_17_7 ++ rows_5_17_8 ++ rows_5_17_9 ++ rows_5_17_10 ++ rows_5_17_11
    ++ rows_5_17_12 ++ rows_5_17_13 ++ rows_5_19_0 ++ rows_5_19_1 ++ rows_5_19_2 ++
    rows_5_19_3 ++ rows_5_19_4 ++ rows_5_19_5 ++ rows_5_19_6 ++ rows_5_23_0 ++ rows_5_23_1 ++
    rows_5_23_2 ++ rows_5_23_3 ++ rows_5_29_0 ++ rows_5_29_1 ++ rows_5_29_2 ++ rows_5_31_0 ++
    rows_5_31_1 ++ rows_5_31_2 ++ rows_5_37_0 ++ rows_5_37_1 ++ rows_5_41_0 ++ rows_5_41_1 ++
    rows_5_43_0 ++ rows_5_43_1 ++ rows_5_47_0 ++ rows_5_53_0 ++ rows_5_59_0 ++ rows_7_11_0 ++
    rows_7_11_1 ++ rows_7_13_0 ++ rows_7_13_1 ++ rows_7_17_0 ++ rows_7_19_0 ++ rows_7_23_0 ++
    rows_11_13_0 ++ rows_11_17_0 ++ rows_13_17_0

set_option maxRecDepth 6000 in
theorem complete : prefixes = table.map Certified.key := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SixCertificates

namespace OddPerfectResearch.PrimitiveRadical.Six

open Five (ratio first_two_odd_gap recover_tail)
open SixBounds

private theorem cap {a b c d e f : ℕ} (A B C D E F : ℕ)
    (hbase : 2≤A ∧ 2≤B ∧ 2≤C ∧ 2≤D ∧ 2≤E ∧ 2≤F)
    (hpoints : A≤a ∧ B≤b ∧ C≤c ∧ D≤d ∧ E≤e ∧ F≤f)
    (hcap : ratio A*ratio B*ratio C*ratio D*ratio E*ratio F ≤ 2)
    (hgain : 2 < ratio a*ratio b*ratio c*ratio d*ratio e*ratio f) : False :=
  (not_lt_of_ge hcap) (hgain.trans_le (product_mono hbase hpoints))

private theorem possible_second {b : ℕ} (pb : b.Prime) (hab : 3<b) (hcut : b<15) :
    b ∈ ([5,7,11,13] : List ℕ) := by
  interval_cases b <;> first | decide | norm_num at pb

private theorem sorted_six (table : List SixFinite.Certified)
    (complete : SixFinite.prefixes = table.map SixFinite.Certified.key) (a b c d e f : ℕ)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pe : e.Prime) (pf : f.Prime)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d) (oe : Odd e) (of' : Odd f)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (ef : e<f)
    (excess : 2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)) < a*b*c*d*e*f)
    (small : 2*(a*b*c*d*e*f - 2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1))) < 5+a)
    (oddGap : Odd (a*b*c*d*e*f - 2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)))) :
    a=3 ∧ SixFinite.expected b c d e f := by
  have hactual := (ratio_iff a b c d e f
    ⟨pa.two_le,pb.two_le,pc.two_le,pd.two_le,pe.two_le,pf.two_le⟩).mpr excess
  have hab := first_two_odd_gap oa ob ab
  have hbc := first_two_odd_gap ob oc bc
  have hcd := first_two_odd_gap oc od cd
  have hde := first_two_odd_gap od oe de
  have hef := first_two_odd_gap oe of' ef
  have h3 : a=3 := by
    by_contra h
    have h5 : 5≤a := by
      have ha := pa.two_le
      obtain ⟨i,hi⟩ := oa
      omega
    have hc11 : 11≤c := by
      have hc9 : c≠9 := fun h => (show ¬ Nat.Prime 9 by decide) (h ▸ pc)
      obtain ⟨i,hi⟩ := oc
      omega
    have he17 : 17≤e := by
      have he15 : e≠15 := fun h => (show ¬ Nat.Prime 15 by decide) (h ▸ pe)
      obtain ⟨i,hi⟩ := oe
      omega
    exact cap 5 7 11 13 17 19 (by decide) (by omega) (by norm_num [ratio]) hactual
  subst a
  have hb15 : b<15 := by
    by_contra! h
    exact cap 3 15 17 19 21 23 (by decide) (by omega) (by norm_num [ratio]) hactual
  have hc61 : c<61 := by
    by_contra! h
    exact cap 3 5 61 63 65 67 (by decide) (by omega) (by norm_num [ratio]) hactual
  let g := 3*b*c*d*e*f - 2*((3-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1))
  have hg : 0 < g := Nat.sub_pos_of_lt excess
  change 2*g < 5+3 at small
  change Odd g at oddGap
  have hg3 : g≤3 := by omega
  have hglist : g=1 ∨ g=3 := by
    obtain ⟨i,hi⟩ := oddGap
    omega
  have hgap : 3*b*c*d*e*f = 4*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)+g := by
    have htotal := Nat.sub_add_cancel excess.le
    change g + 2*((3-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)) = _ at htotal
    rw [← htotal]
    norm_num
    ring
  let P := 3*b*c
  let D := 4*(b-1)*(c-1)
  have hb := Nat.sub_pos_of_lt pb.one_lt
  have hc := Nat.sub_pos_of_lt pc.one_lt
  have hd := Nat.sub_pos_of_lt pd.one_lt
  have he := Nat.sub_pos_of_lt pe.one_lt
  have hsmall : g<D := by
    have hpos : 0 < (b-1)*(c-1) := by positivity
    dsimp [D]
    nlinarith only [hg3,hpos]
  have hPD := prefix_below_limit P D d e f g pd.pos pe.pos pf.pos hsmall hgap
  have hrel : 2 < ratio 3*ratio b*ratio c*ratio d*ratio d*ratio d :=
    hactual.trans_le (product_mono (by have := pb.two_le; omega) (by omega))
  have hscaled := (ratio_iff 3 b c d d d
    ⟨by decide,pb.two_le,pc.two_le,pd.two_le,pd.two_le,pd.two_le⟩).mp hrel
  have hgain : D*(d-1)^3 < P*d^3 := by
    dsimp [D,P]
    norm_num at hscaled
    nlinarith only [hscaled]
  have hdBound := upper_from_three P D d hPD pd.pos hgain
  have hm : g < D*(d-1)*(e-1) := by
    have hpos : 0 < (b-1)*(c-1)*(d-1)*(e-1) := by positivity
    dsimp [D]
    nlinarith only [hg3,hpos]
  obtain ⟨heLower,heBound,hfEq⟩ := recover_tail (P*d) (D*(d-1)) e f g hg hm pe.pos ef hgap
  have hrow := SixFinite.row_from_table table complete b c d e (possible_second pb ab hb15) hc61 bc cd de pc pd oe hdBound heLower heBound
  exact ⟨rfl,SixFinite.expected_of_row b c d e f g hrow hglist de ef pe pf hgap hfEq⟩

private theorem six_prime_case_of_table (table : List SixFinite.Certified)
    (complete : SixFinite.prefixes = table.map SixFinite.Certified.key) (n : ℕ) (hn : 0 < n) (hcard : n.primeFactors.card = 6)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  rcases Nat.even_or_odd n with heven | hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_contra! hall
  let f := n.primeFactors.orderEmbOfFin hcard
  have hf (i : Fin 6) : f i ∈ n.primeFactors := n.primeFactors.orderEmbOfFin_mem hcard i
  have hp (i : Fin 6) : (f i).Prime := Nat.prime_of_mem_primeFactors (hf i)
  have ho (i : Fin 6) : Odd (f i) := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hf i))
  have hprod (u : ℕ → ℕ) : n.primeFactors.prod u =
      u (f 0) * u (f 1) * u (f 2) * u (f 3) * u (f 4) * u (f 5) := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [n.primeFactors.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 6, u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ, mul_assoc]
  have hR := hprod id
  have hF := hprod (fun q => q-1)
  obtain ⟨hgap,hbound⟩ := counterexample_gap n (f 0) hn (hf 0) hnd hprimitive hall
  have hoddgap := odd_radical_gap n hodd hgap
  rw [hR,hF] at hgap hbound hoddgap
  rw [hcard] at hbound
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := sorted_six table complete (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (ho 0) (ho 1) (ho 2) (ho 3) (ho 4) (ho 5)
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) (f.strictMono (by decide)) hgap hbound hoddgap
  have himage : Finset.univ.image f = n.primeFactors := n.primeFactors.image_orderEmbOfFin_univ hcard
  have hfin : (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide
  have hs : n.primeFactors = {3,5,17,257,117163,148727} := by
    rw [←himage, hfin]
    simp [h0,h1,h2,h3,h4,h5]
  obtain ⟨q,hq,hsmall⟩ := CandidateWitness.six_prime_support n hn hs hprimitive
  exact (not_lt_of_ge (hall q hq)) hsmall

/-- Every primitive nondeficient number with six distinct prime factors has
a shifted prime-power component strictly below twice its radical. -/
theorem six_prime_case (n : ℕ) (hn : 0 < n) (hcard : n.primeFactors.card = 6)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id :=
  six_prime_case_of_table SixCertificates.table SixCertificates.complete n hn hcard hnd hprimitive

end OddPerfectResearch.PrimitiveRadical.Six

namespace OddPerfectResearch.PrimitiveRadical.Small

open Five (ratio ratio_le first_two_odd_gap recover_tail)

private theorem ratio_product (xs : List ℕ) :
    (xs.map ratio).prod = (xs.prod : ℚ) / ((xs.map (·-1)).prod : ℕ) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.prod_cons, ih, ratio, div_mul_div_comm, Nat.cast_mul]

private theorem ratio_gain (xs : List ℕ) (hmin : ∀ a ∈ xs, 3≤a)
    (excess : 2*(xs.map (·-1)).prod < xs.prod) : 2 < (xs.map ratio).prod := by
  have hpos : 0 < (xs.map (·-1)).prod := by
    apply List.prod_pos
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    have := hmin a ha
    omega
  rw [ratio_product, lt_div_iff₀ (by exact_mod_cast hpos)]
  exact_mod_cast excess

private theorem cap (lower actual : List ℕ)
    (hpoints : List.Forall₂ (fun a b => 2≤a ∧ a≤b) lower actual)
    (hcap : (lower.map ratio).prod ≤ 2) (hgain : 2 < (actual.map ratio).prod) : False := by
  apply (not_lt_of_ge hcap) (hgain.trans_le ?_)
  clear hcap hgain
  have pos (p : ℕ) : 0≤ratio p := by dsimp [ratio]; positivity
  induction hpoints with
  | nil => exact le_rfl
  | @cons a b xs ys hab _ ih =>
    simp only [List.map_cons, List.prod_cons]
    apply mul_le_mul (ratio_le hab.1 hab.2) ih _ (pos a)
    apply List.prod_nonneg
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact pos q

private theorem gap_one {R F : ℕ} (hp : 2*F<R) (hs : 2*(R-2*F)<6)
    (ho : Odd (R-2*F)) : R=2*F+1 := by
  obtain ⟨j,hj⟩ := ho
  omega

local macro "bounds_from_spacing" : tactic =>
  `(tactic| (simp [List.forall₂_cons] <;> omega))

private theorem four_last_pair {c d : ℕ} (hc : c.Prime) (hd : d.Prime) (hcd : c<d)
    (hgap : 15*c*d = 16*(c-1)*(d-1)+1) : False := by
  have hcmin := hc.two_le
  obtain ⟨hl,hu,hdEq⟩ := recover_tail 15 16 c d 1 (by decide) (by omega) hc.pos hcd hgap
  norm_num at hl hu
  have hprod : (c-16)*(d-16) = 239 := by
    zify [show 16≤c by omega,show 16≤d by omega,show 1≤c by omega,show 1≤d by omega] at hgap ⊢
    nlinarith only [hgap]
  have hdiv : c-16 ∣ 239 := ⟨d-16,hprod.symm⟩
  have hfac := (Nat.dvd_prime (show Nat.Prime 239 by norm_num)).mp hdiv
  have h17 : c=17 := by omega
  subst c
  norm_num at hdEq
  exact (show ¬ Nat.Prime 255 by norm_num) (hdEq ▸ hd)

private theorem no_short_support (xs : List ℕ) (hlen : xs.length≤4) (hsort : xs.SortedLT)
    (hprime : ∀ p ∈ xs, p.Prime) (hodd : ∀ p ∈ xs, Odd p)
    (excess : 2*(xs.map (·-1)).prod < xs.prod)
    (small : ∀ a ∈ xs, 2*(xs.prod-2*(xs.map (·-1)).prod) < xs.length-1+a)
    (oddGap : Odd (xs.prod-2*(xs.map (·-1)).prod)) : False := by
  have low (p : ℕ) (hp : p ∈ xs) : 3≤p := by
    have := (hprime p hp).two_le
    obtain ⟨j,hj⟩ := hodd p hp
    omega
  have jump (p : ℕ) (hp : p ∈ xs) : p=3 ∨ 5≤p := by
    have := low p hp
    obtain ⟨j,hj⟩ := hodd p hp
    omega
  have gain := ratio_gain xs low excess
  have spacing : xs.Pairwise (fun p q => p+2≤q) :=
    hsort.pairwise.imp_of_mem (fun hp hq h => first_two_odd_gap (hodd _ hp) (hodd _ hq) h)
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,ys⟩⟩⟩⟩⟩
  · simp at excess
  · have := low a (by simp)
    exact cap [3] [a] (by bounds_from_spacing) (by norm_num [ratio]) gain
  · have := low a (by simp)
    simp at spacing
    exact cap [3,5] [a,b] (by bounds_from_spacing) (by norm_num [ratio]) gain
  · simp at spacing
    have ha : a=3 := by
      rcases jump a (by simp) with h | h
      · exact h
      · exact False.elim (cap [5,7,9] [a,b,c] (by bounds_from_spacing) (by norm_num [ratio]) gain)
    subst a
    have hb7 : b<7 := by
      by_contra! h
      exact cap [3,7,9] [3,b,c] (by bounds_from_spacing) (by norm_num [ratio]) gain
    have hb : b=5 := by
      obtain ⟨j,hj⟩ := hodd b (by simp)
      omega
    subst b
    have hs := small 3 (by simp)
    simp only [List.length_cons, List.length_nil] at hs
    have heq := gap_one excess (by omega) oddGap
    simp at heq
    have hc : c=15 := by omega
    have pc := hprime c (by simp)
    exact (show ¬ Nat.Prime 15 by decide) (hc ▸ pc)
  · simp at spacing
    have ha : a=3 := by
      rcases jump a (by simp) with h | h
      · exact h
      · exact False.elim (cap [5,7,9,11] [a,b,c,d] (by bounds_from_spacing) (by norm_num [ratio]) gain)
    subst a
    have hb11 : b<11 := by
      by_contra! h
      exact cap [3,11,13,15] [3,b,c,d] (by bounds_from_spacing) (by norm_num [ratio]) gain
    have pb := hprime b (by simp)
    have hb : b=5 ∨ b=7 := by
      have hbl : 5≤b := by omega
      interval_cases b <;> first | decide | norm_num at pb
    have hs := small 3 (by simp)
    simp only [List.length_cons, List.length_nil] at hs
    have heq := gap_one excess (by omega) oddGap
    have pc := hprime c (by simp)
    have pd := hprime d (by simp)
    rcases hb with rfl | rfl
    · apply four_last_pair pc pd (by omega)
      simp at heq
      nlinarith only [heq]
    · simp at heq
      omega
  · simp at hlen
    omega

end OddPerfectResearch.PrimitiveRadical.Small

namespace OddPerfectResearch.PrimitiveRadical

/-- A primitive nondeficient positive integer with at most six distinct prime
factors has a shifted prime-power component strictly below twice its radical.
The odd cases with three or four prime factors appear in Zelinsky, Lemma 4. -/
theorem at_most_six_prime_case (n : ℕ) (hn : 0 < n) (hcard : n.primeFactors.card ≤ 6)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  by_cases h6 : n.primeFactors.card = 6
  · exact Six.six_prime_case n hn h6 hnd hprimitive
  by_cases h5 : n.primeFactors.card = 5
  · exact Five.five_prime_case n hn h5 hnd hprimitive
  rcases Nat.even_or_odd n with heven | hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_contra! hall
  have hne : n≠1 := by rintro rfl; norm_num at hnd
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hne
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
  let xs := n.primeFactors.sort
  have hmem (q : ℕ) : q ∈ xs ↔ q ∈ n.primeFactors := Finset.mem_sort (·≤·)
  have hlen : xs.length = n.primeFactors.card := Finset.length_sort (·≤·)
  have hset : xs.toFinset = n.primeFactors := by ext q; simpa only [List.mem_toFinset] using hmem q
  have hprod (u : ℕ → ℕ) : n.primeFactors.prod u = (xs.map u).prod := by
    rw [←hset]
    exact List.prod_toFinset u (n.primeFactors.sort_nodup (·≤·))
  have hR : n.primeFactors.prod id = xs.prod := by simpa using hprod id
  have hF := hprod (fun q => q-1)
  have hgap := (counterexample_gap n p hn hpf hnd hprimitive hall).1
  have hoddgap := odd_radical_gap n hodd hgap
  rw [hR,hF] at hgap hoddgap
  apply Small.no_short_support xs (by omega) n.primeFactors.sortedLT_sort
    (fun q hq => Nat.prime_of_mem_primeFactors ((hmem q).mp hq))
    (fun q hq => hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors ((hmem q).mp hq))) hgap _ hoddgap
  intro a ha
  have h := (counterexample_gap n a hn ((hmem a).mp ha) hnd hprimitive hall).2
  simpa only [hR,hF,hlen] using h

end OddPerfectResearch.PrimitiveRadical
