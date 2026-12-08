import Mathlib

/-!
# Small prime-power components of primitive non-deficient numbers

The even case follows Zelinsky, JIS 29 (2026), Proposition 6. For odd numbers,
a hypothetical failure forces a short interval for an integer involving the
radical and its totient. We rule out the two candidate prime supports from the
finite enumeration through seven distinct prime factors. The five-prime case
is completely proved in Lean, including its finite enumeration.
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
    d < 2*D/(D-P)+1 ∧ e = (D*(d-1)-g)/(D*(d-1)-P*d) := by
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
  constructor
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
  obtain ⟨hdBound,heq⟩ := recover_tail (3*b*c) (4*(b-1)*(c-1)) d e g hg hm pd.pos de hgap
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
