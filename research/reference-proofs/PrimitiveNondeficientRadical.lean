import Mathlib

/-!
# Small prime-power components of primitive non-deficient numbers

The even case follows Zelinsky, JIS 29 (2026), Proposition 6. For odd numbers,
a hypothetical failure forces a short interval for an integer involving the
radical and its totient. The last section rules out both prime supports left
by the external finite enumeration through seven distinct prime factors.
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
