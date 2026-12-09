import Mathlib

/-!
# Small prime-power components of primitive non-deficient numbers

The even case follows Zelinsky, JIS 29 (2026), Proposition 6. For odd numbers,
a hypothetical failure forces a short interval for an integer involving the
radical and its totient. We rule out the two candidate prime supports from the
finite enumeration through seven distinct prime factors. All cases with at most seven
distinct prime factors are proved in Lean. The three- and four-prime cases also appear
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

/-- Normalized (weak) nondeficiency on the full set of prime powers. -/
theorem counterexample_abundant_product (n : ℕ) (hn : 0 < n)
    (hnd : 2*n ≤ n.divisors.sum id) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q - 1)
    2*(F:ℚ) ≤ (R:ℚ) * ∏ q ∈ S, (1-1/(q:ℚ)^(n.factorization q+1)) := by
  classical
  let S := n.primeFactors
  let a (q : ℕ) := n.factorization q
  let R := S.prod id
  let F := ∏ q ∈ S, (q - 1)
  have hpr (q) (hq : q∈S) := Nat.prime_of_mem_primeFactors hq
  have hprod : ∏ q ∈ S, q^(a q) = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hF : 0<F := Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (hpr q hq).one_lt
  have hn' : 0<(n:ℚ) := by exact_mod_cast hn
  have hF' : 0<(F:ℚ) := by exact_mod_cast hF
  have hsig := normalised_sigma S a hpr
  rw [hprod] at hsig
  change (F:ℚ)*(n.divisors.sum id:ℕ) = (n:ℚ)*R*(∏ q∈S, (1-1/(q:ℚ)^(a q+1))) at hsig
  have hnd' : 2*(n:ℚ) ≤ (n.divisors.sum id:ℕ) := by exact_mod_cast hnd
  have hineq := mul_le_mul_of_nonneg_left hnd' hF'.le
  rw [hsig] at hineq
  have hscaled : (n:ℚ)*(2*F) ≤ n*(R * (∏ q∈S, (1-1/(q:ℚ)^(a q+1)))) := by
    nlinarith only [hineq]
  exact le_of_not_gt fun hh => (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hh hn')

/-- Normalized strict deficiency after lowering the exponent of a chosen
prime factor. This uses only positivity of the input and deficiency of its
proper divisors. -/
theorem counterexample_deficient_product (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hprimitive : ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2*d) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q - 1)
    (R : ℚ) * (∏ q ∈ S, (1 - (if q=p then (p:ℚ) else 1) /
      (q:ℚ)^(n.factorization q+1))) < 2*F := by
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
  have hm' : 0<(m:ℚ) := by exact_mod_cast hmpos
  have hF' : 0<(F:ℚ) := by exact_mod_cast hF
  have hsig := normalised_sigma S b hpr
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

/-- Necessary integer gap for a counterexample to the full primitive-component
radical bound, directly from the hypotheses of the frozen project target. -/
theorem counterexample_gap (n p : ℕ) (hn : 0<n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ q ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ q^(n.factorization q+1)) :
    let R := n.primeFactors.prod id
    let F := ∏ q ∈ n.primeFactors, (q - 1)
    2*F < R ∧ 2*(R-2*F) < n.primeFactors.card-1+p := by
  have hR : 0 < n.primeFactors.prod id :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  exact gap_of_abundancy_products n.primeFactors (fun q => n.factorization q) p _ _ hp hR hall
    (counterexample_abundant_product n hn hnd)
    (counterexample_deficient_product n p hn hp hprimitive)

/-- The radical gap is bounded by the actual errors of all prime-power
components, with the chosen error counted `p` times. -/
theorem counterexample_gap_weighted (n p : ℕ) (hn : 0<n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ q ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ q^(n.factorization q+1)) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q - 1)
    ((R-2*F:ℕ):ℚ) < ∑ q ∈ S, (R:ℚ)*(if q=p then (p:ℚ) else 1) /
      (q:ℚ)^(n.factorization q+1) := by
  classical
  let S := n.primeFactors
  let R := S.prod id
  let F := ∏ q ∈ S, (q-1)
  let T (q : ℕ) : ℚ := (q:ℚ)^(n.factorization q+1)
  let w (q : ℕ) : ℚ := if q=p then p else 1
  let x (q : ℕ) : ℚ := w q / T q
  have hFR : 2*F < R := (counterexample_gap n p hn hp hnd hprimitive hall).1
  have hd : (R:ℚ) * (∏ q ∈ S, (1 - x q)) < 2*F :=
    counterexample_deficient_product n p hn hp hprimitive
  have hx (q) (hq : q ∈ S) : 0 ≤ x q ∧ x q ≤ 1 := by
    have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
    have hqone : 1 ≤ q := hqpos
    have hqpow : q ≤ q^(n.factorization q+1) := Nat.le_self_pow (by omega) q
    have htpos : 0 < T q := by dsimp [T]; positivity
    have hw : 0 ≤ w q := by by_cases heq : q=p <;> simp [w, heq]
    refine ⟨div_nonneg hw htpos.le, (div_le_one htpos).2 ?_⟩
    by_cases heq : q=p
    · subst q
      simpa only [w, ite_eq_left rfl, T] using
        (show (p:ℚ) ≤ (p:ℚ)^(n.factorization p+1) by exact_mod_cast hqpow)
    · simpa only [w, ite_eq_right heq, T] using
        (show (1:ℚ) ≤ (q:ℚ)^(n.factorization q+1) by exact_mod_cast hqone.trans hqpow)
  have hsmall := (mul_le_mul_of_nonneg_left (one_sub_sum_le_prod_complements S x hx)
    (show (0:ℚ) ≤ R by positivity)).trans_lt hd
  change ((R-2*F:ℕ):ℚ) < ∑ q ∈ S, (R:ℚ)*w q/T q
  calc
    ((R-2*F:ℕ):ℚ) = (R:ℚ)-2*F := by rw [Nat.cast_sub hFR.le]; push_cast; ring
    _ < R * ∑ q ∈ S, x q := by linarith only [hsmall]
    _ = ∑ q ∈ S, (R:ℚ)*w q/T q := by simp only [Finset.mul_sum, x, mul_div_assoc]

/-- The same bound as a sum of the unweighted component errors and one
additional error at the selected prime. -/
theorem counterexample_gap_split (n p : ℕ) (hn : 0<n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ q ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ q^(n.factorization q+1)) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q - 1)
    let E (q : ℕ) := (R:ℚ)/(q:ℚ)^(n.factorization q+1)
    ((R-2*F:ℕ):ℚ) < (∑ q ∈ S, E q) + ((p:ℚ)-1)*E p := by
  classical
  let S := n.primeFactors
  let R := S.prod id
  let E (q : ℕ) := (R:ℚ)/(q:ℚ)^(n.factorization q+1)
  let w (q : ℕ) := (R:ℚ)*(if q=p then (p:ℚ) else 1)/(q:ℚ)^(n.factorization q+1)
  have hpS : p ∈ S := hp
  have he : (∑ q ∈ S.erase p, w q) = ∑ q ∈ S.erase p, E q :=
    Finset.sum_congr rfl fun q hq => by simp [w, E, (Finset.mem_erase.mp hq).1]
  apply (counterexample_gap_weighted n p hn hp hnd hprimitive hall).trans_eq
  change ∑ q ∈ S, w q = (∑ q ∈ S, E q) + ((p:ℚ)-1)*E p
  rw [← Finset.sum_erase_add S w hpS, ← Finset.sum_erase_add S E hpS, he]
  simp [w, E]
  ring

/-- A finite certificate may replace each true denominator by any proven
positive lower bound for that individual prime-power component. -/
theorem counterexample_gap_of_component_bounds (n p : ℕ) (hn : 0<n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ q ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ q^(n.factorization q+1))
    (B : ℕ → ℕ)
    (hB : ∀ q ∈ n.primeFactors, 0 < B q ∧ B q ≤ q^(n.factorization q+1)) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q - 1)
    ((R-2*F:ℕ):ℚ) < ∑ q ∈ S, (R:ℚ)*(if q=p then (p:ℚ) else 1)/(B q:ℚ) := by
  apply (counterexample_gap_weighted n p hn hp hnd hprimitive hall).trans_le
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hBpos, hBle⟩ := hB q hq
  have hw : 0 ≤ (if q=p then (p:ℚ) else 1) := by split <;> positivity
  apply div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hw)
  · exact_mod_cast hBpos
  · exact_mod_cast hBle

/-- A certificate supplies an exponent per prime and checks that the
preceding power is still below twice the radical. -/
theorem counterexample_gap_of_exponent_bounds (n p : ℕ) (hn : 0<n) (hp : p ∈ n.primeFactors)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d)
    (hall : ∀ q ∈ n.primeFactors, 2*n.primeFactors.prod id ≤ q^(n.factorization q+1))
    (k : ℕ → ℕ) (hk : ∀ q ∈ n.primeFactors, q^(k q) < 2*n.primeFactors.prod id) :
    let S := n.primeFactors
    let R := S.prod id
    let F := ∏ q ∈ S, (q - 1)
    ((R-2*F:ℕ):ℚ) < ∑ q ∈ S, (R:ℚ)*(if q=p then (p:ℚ) else 1)/(q:ℚ)^(k q+1) := by
  have hb (q : ℕ) (hq : q ∈ n.primeFactors) :
      0 < q^(k q+1) ∧ q^(k q+1) ≤ q^(n.factorization q+1) := by
    have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
    refine ⟨pow_pos hqpos _, Nat.pow_le_pow_right hqpos ?_⟩
    by_contra! he
    have h := Nat.pow_le_pow_right hqpos (by omega : n.factorization q+1 ≤ k q)
    exact (not_le_of_gt ((hk q hq).trans_le (hall q hq))) h
  simpa only [Nat.cast_pow] using counterexample_gap_of_component_bounds n p hn hp hnd hprimitive
    hall (fun q => q^(k q+1)) hb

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

namespace OddPerfectResearch.PrimitiveRadical.SevenWithoutThree

open Five (ratio)
open _root_.OddPerfectResearch.PrimitiveRadical.Small (ratio_gain cap)

private theorem next_prime_bound {p lo hi : ℕ} (hp : p.Prime) (hl : lo≤p)
    (noPrime : ∀ j ∈ List.range hi, lo≤j → ¬ j.Prime) : hi≤p := by
  by_contra! hu
  exact noPrime p (List.mem_range.mpr hu) hl hp

private theorem classified (a b c d e f g : ℕ) (ha5 : 5≤a)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pe : e.Prime) (pf : f.Prime) (pg : g.Prime)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (ef : e<f) (fg : f<g)
    (gain : 2 < ([a,b,c,d,e,f,g].map ratio).prod) :
    a=5 ∧ b=7 ∧ c=11 ∧ d=13 ∧ e=17 ∧ f=19 := by
  have h7 : 7≤b := next_prime_bound (lo:=6) pb (by omega) (by decide)
  have h11 : 11≤c := next_prime_bound (lo:=8) pc (by omega) (by decide)
  have h13 : 13≤d := next_prime_bound (lo:=12) pd (by omega) (by decide)
  have h17 : 17≤e := next_prime_bound (lo:=14) pe (by omega) (by decide)
  have h19 : 19≤f := next_prime_bound (lo:=18) pf (by omega) (by decide)
  have hf : f=19 := by
    by_contra hh
    have h23 : 23≤f := next_prime_bound (lo:=20) pf (by omega) (by decide)
    have h29 : 29≤g := next_prime_bound (lo:=24) pg (by omega) (by decide)
    exact cap [5,7,11,13,17,23,29] [a,b,c,d,e,f,g]
      (by simp [List.forall₂_cons]; omega) (by norm_num [ratio]) gain
  have he : e=17 := by
    by_contra hh
    have : 19≤e := next_prime_bound (lo:=18) pe (by omega) (by decide)
    omega
  have hd : d=13 := by
    by_contra hh
    have : 17≤d := next_prime_bound (lo:=14) pd (by omega) (by decide)
    omega
  have hc : c=11 := by
    by_contra hh
    have : 13≤c := next_prime_bound (lo:=12) pc (by omega) (by decide)
    omega
  have hb : b=7 := by
    by_contra hh
    have : 11≤b := next_prime_bound (lo:=8) pb (by omega) (by decide)
    omega
  have ha : a=5 := by
    by_contra hh
    have : 7≤a := next_prime_bound (lo:=6) pa (by omega) (by decide)
    omega
  exact ⟨ha,hb,hc,hd,he,hf⟩

private theorem impossible (a b c d e f g : ℕ) (ha5 : 5≤a)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (pe : e.Prime) (pf : f.Prime) (pg : g.Prime)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (ef : e<f) (fg : f<g)
    (excess : 2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)*(g-1)) < a*b*c*d*e*f*g)
    (small : 2*(a*b*c*d*e*f*g-2*((a-1)*(b-1)*(c-1)*(d-1)*(e-1)*(f-1)*(g-1))) < 6+a) : False := by
  have gain := ratio_gain [a,b,c,d,e,f,g] (by simp; omega) (by simpa [mul_assoc] using excess)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := classified a b c d e f g ha5 pa pb pc pd pe pf pg ab bc cd de ef fg gain
  norm_num at excess small
  omega

end OddPerfectResearch.PrimitiveRadical.SevenWithoutThree

namespace OddPerfectResearch.PrimitiveRadical

/-- The radical bound for seven distinct prime factors when three does not divide the integer. -/
theorem seven_prime_case_of_not_three_dvd (n : ℕ) (hn : 0 < n) (hcard : n.primeFactors.card=7)
    (hthree : ¬ 3 ∣ n) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  rcases Nat.even_or_odd n with heven | hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_contra! hall
  let f := n.primeFactors.orderEmbOfFin hcard
  have hf (i : Fin 7) : f i ∈ n.primeFactors := n.primeFactors.orderEmbOfFin_mem hcard i
  have hp (i : Fin 7) : (f i).Prime := Nat.prime_of_mem_primeFactors (hf i)
  have hmin : 5≤f 0 := by
    have h0 := (hp 0).two_le
    have hd := Nat.dvd_of_mem_primeFactors (hf 0)
    obtain ⟨j,hj⟩ := hodd.of_dvd_nat hd
    have hne : f 0 ≠ 3 := fun eq => hthree (eq ▸ hd)
    omega
  have hprod (u : ℕ → ℕ) : n.primeFactors.prod u =
      u (f 0) * u (f 1) * u (f 2) * u (f 3) * u (f 4) * u (f 5) * u (f 6) := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [n.primeFactors.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 7, u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ, mul_assoc]
  have hR := hprod id
  have hF := hprod (fun q => q-1)
  obtain ⟨hgap,hbound⟩ := counterexample_gap n (f 0) hn (hf 0) hnd hprimitive hall
  rw [hR,hF] at hgap hbound
  rw [hcard] at hbound
  exact SevenWithoutThree.impossible (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) hmin
    (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6)
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide)) hgap hbound

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical.SevenFermat

open Five (recover_tail)

private theorem phi_rest (T : Finset ℕ)
    (hT : ∀ q ∈ T, (q-1)%3=0 ∨ (q-1)%3=1) :
    (∏ q ∈ T, (q-1))%3=0 ∨ (∏ q ∈ T, (q-1))%3=1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hq := hT p (by simp)
    have h := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hp, Nat.mul_mod]
    rcases hq with hq|hq <;> rcases h with h|h <;> simp [hq,h]

/-- With three in the prime support, the radical cannot exceed twice its
totient by exactly one. -/
theorem gap_ne_one_of_three_mem (S : Finset ℕ) (h3 : 3 ∈ S) (hp : ∀ q ∈ S, q.Prime) :
    S.prod id ≠ 2*(∏ q ∈ S, (q-1))+1 := by
  classical
  intro heq
  have hrest := phi_rest (S.erase 3) (by
    intro q hq
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
    have hpr := hp q hm
    have hn : ¬3 ∣ q := fun hd => hne (((Nat.dvd_prime hpr).mp hd).resolve_left (by decide)).symm
    have hpos := hpr.two_le
    have hmod : q%3 ≠ 0 := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega)
  have hphi := Finset.mul_prod_erase S (fun q => q-1) h3
  have hr : 3 ∣ S.prod id := Finset.dvd_prod_of_mem id h3
  obtain ⟨t,ht⟩ := hr
  norm_num at hphi
  omega

private theorem cofactor_prime : Nat.Prime 75912527034627919 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2,3,2371,5336182133743] },
    .lucas { root := 2, primeFactors := [2,3,5,79] },
    .lucas { root := 3, primeFactors := [2,3,257,3460559101] },
    .lucas { root := 6, primeFactors := [2,3,5,17,678541] },
    .lucas { root := 7, primeFactors := [2,3,5,43,263] }])

private theorem composite_of_factor {n d : ℕ} (h : n.Prime) (hd : d ∣ n) (hne : d≠1) (hn : n≠d) :
    False := hn (((Nat.dvd_prime h).mp hd).resolve_left hne).symm

/-- No two primes can complete the prefix 3, 5, 17, 257, 65537 to a radical
exceeding twice its totient by three. -/
theorem no_fermat_tail (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q<r)
    (hgap : 4294967295*q*r=4294967296*(q-1)*(r-1)+3) : False := by
  have hq2 := hq.two_le
  obtain ⟨hl,hu,_⟩ := recover_tail 4294967295 4294967296 q r 3 (by decide)
    (by omega) hq.pos hqr hgap
  norm_num at hl hu
  let u := q-4294967296
  let v := r-4294967296
  have hu0 : 0 < u := by dsimp [u]; omega
  have hus : u<75912527034627919 := by dsimp [u]; omega
  have hproduct : u*v = 18446744069414584317 := by
    dsimp [u,v]
    zify [show 4294967296≤q by omega,show 4294967296≤r by omega,
      show 1≤q by omega,show 1≤r by omega] at hgap ⊢
    nlinarith only [hgap]
  have hdvd : u ∣ 3^5*75912527034627919 := by
    refine ⟨v,?_⟩
    rw [hproduct]
    decide
  have coprime : Nat.Coprime u 75912527034627919 :=
    (cofactor_prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hus) (Nat.le_of_dvd hu0 h))).symm
  obtain ⟨k,hk,heq⟩ := (Nat.dvd_prime_pow (show Nat.Prime 3 by decide)).mp
    (coprime.dvd_of_dvd_mul_right hdvd)
  have qval : q=4294967296+3^k := by dsimp [u] at heq; omega
  have hv : v = 18446744069414584317 / u := by rw [← hproduct, Nat.mul_div_cancel_left v hu0]
  rw [heq] at hv
  have rval : r=4294967296+18446744069414584317/3^k := by dsimp [v] at hv; omega
  rw [qval] at hq
  rw [rval] at hr
  interval_cases k <;> first
    | exact composite_of_factor (d:=641) hq (by decide +kernel) (by decide) (by decide +kernel)
    | exact composite_of_factor (d:=7) hq (by decide +kernel) (by decide) (by decide +kernel)
    | exact composite_of_factor (d:=5) hq (by decide +kernel) (by decide) (by decide +kernel)
    | exact composite_of_factor (d:=31) hq (by decide +kernel) (by decide) (by decide +kernel)
    | exact composite_of_factor (d:=19) hr (by decide +kernel) (by decide) (by decide +kernel)
    | exact composite_of_factor (d:=5) hr (by decide +kernel) (by decide) (by decide +kernel)

end OddPerfectResearch.PrimitiveRadical.SevenFermat

/-! A complete finite list of the first five prime factors of any seven-prime
support containing three and having radical minus twice its totient equal to three. -/

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixes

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

private theorem below_prefix (P D : ℕ) (xs : List ℕ) (hd : 3 < D) (hne : xs ≠ [])
    (hp : ∀ u ∈ xs, 0 < u) (h : P*xs.prod = D*decreased xs+3) : P < D := by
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

private theorem prefix_gcd (P D n m : ℕ) (h : P*n=D*m+3) : Nat.gcd P D ∣ 3 := by
  have hl := dvd_mul_of_dvd_left (Nat.gcd_dvd_left P D) n
  have hr := dvd_mul_of_dvd_left (Nat.gcd_dvd_right P D) m
  rw [h] at hl
  exact (Nat.dvd_add_right hr).mp hl

/-- Possible next primes after a fixed prefix, with `rem` factors still to choose. -/
def options (P D last rem : ℕ) : List ℕ :=
  (List.range (rem*D/(D-P)+1)).filter fun p =>
    last < p && P*p < D*(p-1) && Nat.gcd (P*p) (D*(p-1)) ∣ 3 &&
      D*(p-1)^rem < P*p^rem && p.Prime

private theorem option_mem (P D last p : ℕ) (xs : List ℕ) (hp : p.Prime)
    (hd : 3 < D) (hl : last < p) (hne : xs ≠ []) (hx : ∀ t ∈ xs, p ≤ t)
    (heq : P*p*xs.prod=D*(p-1)*decreased xs+3) :
    p ∈ options P D last (xs.length+1) := by
  let ys := p::xs
  have hy : ∀ t ∈ ys, p ≤ t := by simpa [ys] using hx
  have heq' : P*ys.prod=D*decreased ys+3 := by simpa [ys,decreased,mul_assoc] using heq
  have hpd := below_prefix P D ys hd (by simp [ys]) (fun t ht => hp.pos.trans_le (hy t ht)) heq'
  have hp' : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hdnext : 3 < D*(p-1) := by nlinarith [Nat.mul_le_mul_left D hp']
  have hnext := below_prefix (P*p) (D*(p-1)) xs hdnext hne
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
  exact ⟨by omega,⟨⟨⟨⟨hl,hnext⟩,prefix_gcd _ _ _ _ heq⟩,hpow⟩,hp⟩⟩

/-- For each chosen fifth prime `e`, the last two primes start below the displayed
quotient. This inexpensive test excludes prefixes whose allowable tail is empty. -/
def optionsFifth (P D d : ℕ) : List ℕ :=
  (options P D d 3).filter fun e => e < 2*(D*(e-1))/(D*(e-1)-P*e)

/-- Each tuple records the primes following the initial factor three, in increasing order. -/
def prefixes : List (ℕ × ℕ × ℕ × ℕ) :=
  (options 3 4 3 6).flatMap fun b =>
    (options (3*b) (4*(b-1)) b 5).flatMap fun c =>
      (options (3*b*c) (4*(b-1)*(c-1)) c 4).flatMap fun d =>
        (optionsFifth (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d).map fun e => (b,c,d,e)

/-- Every seven-prime counterexample with smallest prime three and gap three occurs
in the finite prefix list. The primality hypotheses concern ordinary rational primes. -/
theorem mem_prefixes (b c d e q r : ℕ)
    (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pe : e.Prime) (pq : q.Prime) (_pr : r.Prime)
    (h3b : 3<b) (hbc : b<c) (hcd : c<d) (hde : d<e) (heq : e<q) (hqr : q<r)
    (hgap : 3*b*c*d*e*q*r=4*(b-1)*(c-1)*(d-1)*(e-1)*(q-1)*(r-1)+3) :
    (b,c,d,e) ∈ prefixes := by
  have hDb : 3 < 4*(b-1) := by omega
  have hDc : 3 < 4*(b-1)*(c-1) := by nlinarith [Nat.mul_le_mul_left (4*(b-1)) (show 1 ≤ c-1 by omega)]
  have hDd : 3 < 4*(b-1)*(c-1)*(d-1) := by
    nlinarith [Nat.mul_le_mul_left (4*(b-1)*(c-1)) (show 1≤d-1 by omega)]
  have hDe : 3 < 4*(b-1)*(c-1)*(d-1)*(e-1) := by
    nlinarith [Nat.mul_le_mul_left (4*(b-1)*(c-1)*(d-1)) (show 1≤e-1 by omega)]
  have hb := option_mem 3 4 3 b [c,d,e,q,r] pb (by decide) h3b (by simp)
    (by simp; omega) (by simpa [decreased,mul_assoc] using hgap)
  have hc := option_mem (3*b) (4*(b-1)) b c [d,e,q,r] pc hDb hbc (by simp)
    (by simp; omega) (by simpa [decreased,mul_assoc] using hgap)
  have hd := option_mem (3*b*c) (4*(b-1)*(c-1)) c d [e,q,r] pd hDc hcd (by simp)
    (by simp; omega) (by simpa [decreased,mul_assoc] using hgap)
  have he := option_mem (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d e [q,r] pe hDd hde (by simp)
    (by simp; omega) (by simpa [decreased,mul_assoc] using hgap)
  have hq := option_mem (3*b*c*d*e) (4*(b-1)*(c-1)*(d-1)*(e-1)) e q [r] pq hDe heq (by simp)
    (by simp; omega) (by simpa [decreased,mul_assoc] using hgap)
  have hcap := List.mem_range.mp (List.mem_filter.mp hq).1
  change q < 2 * (4*(b-1)*(c-1)*(d-1)*(e-1)) / (4*(b-1)*(c-1)*(d-1)*(e-1) - 3*b*c*d*e) + 1 at hcap
  have efinal : e ∈ optionsFifth (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d :=
    List.mem_filter.mpr ⟨he,decide_eq_true (by omega)⟩
  exact List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,
    List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨e,efinal,rfl⟩⟩⟩⟩


end OddPerfectResearch.PrimitiveRadical.SevenPrefixes

namespace OddPerfectResearch.PrimitiveRadical.SevenInterval

/-- The component contribution `R / p^e` in units of 1/1024. The lower end
of the prime interval and a lower bound on the exponent bound the power. -/
def upperTerm (Rlo Rhi : ℕ) (window : ℕ × ℕ) : ℕ :=
  let exponent := max 2 (Nat.clog window.2 (2*Rlo))
  let power := window.1 ^ exponent
  min 512 (1024*Rhi / power + 1)

theorem term_bound (Rlo R Rhi p lo hi e : ℕ) (hRL : Rlo≤R) (hRH : R≤Rhi)
    (hp : 2≤p) (hl : 0 < lo) (hlo : lo≤p) (hhi : p≤hi) (he : 2≤e) (hw : 2*R≤p^e) :
    1024*((R:ℚ)/(p:ℚ)^e) ≤ (upperTerm Rlo Rhi (lo,hi) : ℚ) := by
  let exponent := max 2 (Nat.clog hi (2*Rlo))
  let W := lo^exponent
  have hWpos : 0 < W := pow_pos hl _
  have hceil : Nat.clog hi (2*Rlo) ≤ e := (Nat.clog_le_iff_le_pow (by omega)).mpr
    ((Nat.mul_le_mul_left 2 hRL).trans (hw.trans (Nat.pow_le_pow_left hhi e)))
  have hW : W≤p^e := (Nat.pow_le_pow_left hlo exponent).trans
    (Nat.pow_le_pow_right (by omega) (max_le he hceil))
  have hpow : (0:ℚ) < (p:ℚ)^e := by exact_mod_cast (pow_pos (by omega : 0<p) e)
  have hround : 1024*Rhi < (1024*Rhi/W+1)*W := by
    have := Nat.div_add_mod (1024*Rhi) W
    have := Nat.mod_lt (1024*Rhi) hWpos
    nlinarith
  change 1024*((R:ℚ)/(p:ℚ)^e) ≤ (↑(min 512 (1024*Rhi/W+1)) : ℚ)
  rw [Nat.cast_min, ← mul_div_assoc]
  apply le_min
  · apply (div_le_iff₀ hpow).mpr
    exact_mod_cast (show 1024*R ≤ 512*p^e by omega)
  · apply (div_le_iff₀ hpow).mpr
    exact_mod_cast (Nat.mul_le_mul_left 1024 hRH).trans
      (hround.le.trans (Nat.mul_le_mul_left _ hW))

def caps (Rlo Rhi : ℕ) (windows : List (ℕ×ℕ)) : List (ℕ×ℕ) :=
  windows.map fun w => (w.2,upperTerm Rlo Rhi w)

def withinBudget (bounds : List (ℕ×ℕ)) : Bool :=
  let total := (bounds.map Prod.snd).sum
  bounds.any fun w => decide (total+(w.1-1)*w.2≤3072)

private theorem sum_bound {bounds : List (ℕ×ℕ)} {ps : List ℕ} {u : ℕ→ℚ}
    (h : List.Forall₂ (fun b p => p≤b.1 ∧ 1024*u p≤b.2) bounds ps) :
    1024*(ps.map u).sum ≤ ((bounds.map Prod.snd).sum : ℕ) := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add hp.2 ih

private theorem matching_prime {bounds : List (ℕ×ℕ)} {ps : List ℕ} {u : ℕ→ℚ}
    (h : List.Forall₂ (fun b p => p≤b.1 ∧ 1024*u p≤b.2) bounds ps) (b : ℕ×ℕ) (hb : b∈bounds) :
    ∃ p∈ps, p≤b.1 ∧ 1024*u p≤b.2 := by
  induction h with
  | nil => simp at hb
  | @cons w p bs ps hp _ ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨p,by simp,hp⟩
    · obtain ⟨q,hq,hle⟩ := ih hb
      exact ⟨q,List.mem_cons_of_mem _ hq,hle⟩

theorem budget_impossible {bounds : List (ℕ×ℕ)} {ps : List ℕ} {u : ℕ→ℚ}
    (h : List.Forall₂ (fun b p => p≤b.1 ∧ 1024*u p≤b.2) bounds ps)
    (hu : ∀ p, 0≤u p) (herror : ∀ p∈ps, 3 < (ps.map u).sum + (p-1:ℕ)*u p)
    (hcheck : withinBudget bounds=true) : False := by
  obtain ⟨w,hw,hbudget⟩ := List.any_eq_true.mp hcheck
  have hB := of_decide_eq_true hbudget
  obtain ⟨p,hp,hupper,hterm⟩ := matching_prime h w hw
  have hs := sum_bound h
  have he := herror p hp
  have hu' : ((p-1:ℕ):ℚ) ≤ (w.1-1:ℕ) := by exact_mod_cast (Nat.sub_le_sub_right hupper 1)
  have hcharge := mul_le_mul hu' hterm (mul_nonneg (by norm_num) (hu p)) (by positivity)
  have hBQ : ((bounds.map Prod.snd).sum : ℚ) + ((w.1-1:ℕ):ℚ)*w.2 ≤ 3072 := by
    exact_mod_cast hB
  nlinarith only [hs,he,hcharge,hBQ]

theorem bounds_sound {ws : List (ℕ×ℕ)} {ps : List ℕ} (Rlo R Rhi : ℕ) (e : ℕ→ℕ)
    (hRL : Rlo≤R) (hRH : R≤Rhi)
    (h : List.Forall₂ (fun w p => 2≤p ∧ 0<w.1 ∧ w.1≤p ∧ p≤w.2 ∧ 2≤e p ∧ 2*R≤p^(e p)) ws ps) :
    List.Forall₂ (fun (b : ℕ×ℕ) (p : ℕ) => p≤b.1 ∧ 1024*((R:ℚ)/(p:ℚ)^(e p))≤b.2)
      (caps Rlo Rhi ws) ps := by
  induction h with
  | nil => exact .nil
  | @cons w p ws ps hp _ ih =>
    obtain ⟨h2,hl,hlo,hhi,he,hw⟩ := hp
    exact .cons ⟨hhi,term_bound Rlo R Rhi p w.1 w.2 (e p) hRL hRH h2 hl hlo hhi he hw⟩ ih

end OddPerfectResearch.PrimitiveRadical.SevenInterval

namespace OddPerfectResearch.PrimitiveRadical.SevenInterval

def rightAt (D t N x : ℕ) : ℕ := (D+N/(t*x-D))/t

theorem rightAt_antitone {D t N a b : ℕ} (h : a≤b) (hl : D<t*a) :
    rightAt D t N b ≤ rightAt D t N a := by
  apply Nat.div_le_div_right
  apply Nat.add_le_add_left
  apply Nat.div_le_div_left (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _)
  exact Nat.sub_pos_of_lt hl

theorem recover_right (P D q r : ℕ) (hP : 3≤P) (hPD : P<D) (hq : 0 < q) (hr : q<r)
    (hcut : D/(D-P)<q) (heq : P*q*r = D*(q-1)*(r-1)+3) :
    r=rightAt D (D-P) (D*P-(D-P)*3) q := by
  let t := D-P
  have ht : 0 < t := Nat.sub_pos_of_lt hPD
  have hu : D<t*q := by
    have h := (Nat.div_lt_iff_lt_mul ht).mp hcut
    simpa only [Nat.mul_comm] using h
  have hv : D<t*r := hu.trans_le (Nat.mul_le_mul_left _ hr.le)
  have hN : t*3≤D*P := Nat.mul_le_mul (Nat.sub_le D P) hP
  have hfact : (t*q-D)*(t*r-D) = D*P - t*3 := by
    dsimp [t] at hu hv hN ⊢
    zify [hPD.le,hu.le,hv.le,hN,hq,show 1≤r by omega] at heq ⊢
    exact (pair_completion_iff (P:ℤ) D q r 3 (by exact_mod_cast hPD)).mpr (by linarith)
  have hdiv : (D*P-t*3)/(t*q-D) = t*r-D := by
    rw [←hfact,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hu)]
  change r=(D+(D*P-t*3)/(t*q-D))/t
  rw [hdiv,Nat.add_sub_of_le hv.le,Nat.mul_div_cancel_left _ ht]

end OddPerfectResearch.PrimitiveRadical.SevenInterval

namespace OddPerfectResearch.PrimitiveRadical.SevenInterval

structure Config where
  fixedPrimes : List ℕ
  last : ℕ
  P : ℕ
  D : ℕ
  t : ℕ
  N : ℕ

def config (b c d e : ℕ) : Config :=
  let P := 3*b*c*d*e
  let D := 4*(b-1)*(c-1)*(d-1)*(e-1)
  let t := D-P
  ⟨[3,b,c,d,e],e,P,D,t,D*P-t*3⟩

def partner (s : Config) (x : ℕ) : ℕ := rightAt s.D s.t s.N x

def disprovesPrime (x : ℕ) :=
  [5,13,3,7,17,23,3037].any fun p => decide (p∣x ∧ p≠x)

def point (s : Config) (q : ℕ) : Bool :=
  let r := partner s q
  if q<r ∧ s.P*q*r=s.D*(q-1)*(r-1)+3 then disprovesPrime q || disprovesPrime r else true

def prune (s : Config) (lo hi : ℕ) : Bool :=
  let rl := max 1 (partner s hi)
  let rh := partner s lo
  let ws := s.fixedPrimes.map (fun p => (p,p)) ++ [(lo,hi),(rl,rh)]
  withinBudget (caps (s.P*lo*rl) (s.P*hi*rh) ws)

def runBlock (s : Config) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, i, n =>
    if n=0 then true else
    if prune s (2*i+1) (2*(i+n-1)+1) then true else
    if n≤32 then (List.range n).all fun j => point s (2*(i+j)+1) else
    let h := n/2
    runBlock s fuel i h && runBlock s fuel (i+h) (n-h)

def firstIndex (s : Config) := (max s.last (s.D/s.t)+1)/2
def endIndex (s : Config) := (2*s.D/s.t+1)/2

def checked (b c d e : ℕ) : Bool :=
  let s := config b c d e
  runBlock s 40 (firstIndex s) (endIndex s-firstIndex s)

theorem screen_false {x : ℕ} (hx : x.Prime) : disprovesPrime x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,hp,hf⟩ := List.any_eq_true.mp h
  obtain ⟨hd,hne⟩ := of_decide_eq_true hf
  have hp1 : p≠1 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; omega
  exact hne (((Nat.dvd_prime hx).mp hd).resolve_left hp1)

theorem point_false (s : Config) (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q<r)
    (hval : r=partner s q) (heq : s.P*q*r = s.D*(q-1)*(r-1)+3) : point s q=false := by
  simp [point,←hval,hqr,heq,screen_false hq,screen_false hr]

theorem runBlock_sound (s : Config) (fuel i n j : ℕ) (hjl : i≤j) (hju : j < i+n)
    (hcheck : runBlock s fuel i n = true)
    (hnopruning : ∀ a b, i≤a → b < i+n → a≤j → j≤b → prune s (2*a+1) (2*b+1) = false) :
    point s (2*j+1) = true := by
  induction fuel generalizing i n with
  | zero => simp [runBlock] at hcheck
  | succ fuel ih =>
    have hn : n≠0 := by omega
    have hpr := hnopruning i (i+n-1) (by omega) (by omega) (by omega) (by omega)
    simp only [runBlock,ite_eq_right hn,hpr,Bool.false_eq_true,ite_false] at hcheck
    by_cases small : n≤32
    · rw [ite_eq_left small] at hcheck
      have hg := List.all_eq_true.mp hcheck (j-i) (List.mem_range.mpr (by omega))
      simpa only [Nat.add_sub_of_le hjl] using hg
    · rw [ite_eq_right small, Bool.and_eq_true] at hcheck
      by_cases left : j < i+n/2
      · exact ih i (n/2) hjl left hcheck.1 (fun a b ha hb hj hk => hnopruning a b ha (by omega) hj hk)
      · exact ih (i+n/2) (n-n/2) (by omega) (by omega) hcheck.2
          (fun a b ha hb hj hk => hnopruning a b (by omega) (by omega) hj hk)

end OddPerfectResearch.PrimitiveRadical.SevenInterval

namespace OddPerfectResearch.PrimitiveRadical.SevenInterval

open Five (recover_tail)

private theorem fixed_windows (xs : List ℕ) (R : ℕ) (exp : ℕ→ℕ)
    (h : ∀ p∈xs, 2≤p ∧ 2≤exp p ∧ 2*R≤p^(exp p)) :
    List.Forall₂ (fun w p => 2≤p ∧ 0<w.1 ∧ w.1≤p ∧ p≤w.2 ∧ 2≤exp p ∧ 2*R≤p^(exp p))
      (xs.map (fun p => (p,p))) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨h2,he,hw⟩ := h x (by simp)
    have hhead : 2≤x ∧ 0<x ∧ x≤x ∧ x≤x ∧ 2≤exp x ∧ 2*R≤x^exp x :=
      ⟨h2,by omega,le_rfl,le_rfl,he,hw⟩
    exact .cons hhead (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

private theorem prune_false (s : Config) (q r lo hi : ℕ) (exp : ℕ→ℕ)
    (hlo : 0 < lo) (hraw : s.D<s.t*lo) (hlq : lo≤q) (hqh : q≤hi) (hr : 0<r)
    (hval : r=partner s q)
    (hsizes : ∀ p∈s.fixedPrimes++[q,r], 2≤p ∧ 2≤exp p ∧ 2*(s.P*q*r)≤p^(exp p))
    (herr : ∀ p∈s.fixedPrimes++[q,r],
      (3:ℚ) < ((s.fixedPrimes++[q,r]).map (fun (x : ℕ) => ((s.P*q*r:ℕ):ℚ)/(x:ℚ)^(exp x))).sum +
        ((p-1:ℕ):ℚ)*(((s.P*q*r:ℕ):ℚ)/(p:ℚ)^(exp p))) : prune s lo hi=false := by
  let rl := max 1 (partner s hi)
  let rh := partner s lo
  let R := s.P*q*r
  have hQr : s.D < s.t*q := hraw.trans_le (Nat.mul_le_mul_left _ hlq)
  have hrl : rl≤r := max_le hr ((rightAt_antitone hqh hQr).trans_eq hval.symm)
  have hrh : r≤rh := hval.le.trans (rightAt_antitone hlq hraw)
  have hRL : s.P*lo*rl≤R := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlq) hrl
  have hRH : R ≤ s.P*hi*rh := Nat.mul_le_mul (Nat.mul_le_mul_left _ hqh) hrh
  obtain ⟨h2q,heq,hwq⟩ := hsizes q (by simp)
  obtain ⟨h2r,her,hwr⟩ := hsizes r (by simp)
  have hfix := fixed_windows s.fixedPrimes R exp (fun p hp => hsizes p (List.mem_append_left _ hp))
  have qpair : 2≤q ∧ 0<lo ∧ lo≤q ∧ q≤hi ∧ 2≤exp q ∧ 2*R≤q^exp q :=
    ⟨h2q,hlo,hlq,hqh,heq,hwq⟩
  have rpair : 2≤r ∧ 0<rl ∧ rl≤r ∧ r≤rh ∧ 2≤exp r ∧ 2*R≤r^exp r :=
    ⟨h2r,by dsimp [rl]; omega,hrl,hrh,her,hwr⟩
  have allWindows : List.Forall₂ (fun (w : ℕ×ℕ) (p : ℕ) =>
      2≤p ∧ 0<w.1 ∧ w.1≤p ∧ p≤w.2 ∧ 2≤exp p ∧ 2*R≤p^(exp p))
      ((s.fixedPrimes.map fun x => (x,x)) ++ [(lo,hi),(rl,rh)]) (s.fixedPrimes++[q,r]) :=
    List.rel_append hfix (.cons qpair (.cons rpair .nil))
  have hcaps := bounds_sound _ _ _ exp hRL hRH allWindows
  apply Bool.eq_false_iff.mpr
  exact budget_impossible hcaps (fun p => by positivity) herr

theorem checked_impossible (b c d e q r : ℕ) (exp : ℕ→ℕ)
    (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pe : e.Prime) (pq : q.Prime) (pr : r.Prime)
    (hb : 3<b) (hbc : b<c) (hcd : c<d) (hde : d<e) (heq : e<q) (hqr : q<r)
    (hcheck : checked b c d e=true) :
    let ps := [3,b,c,d,e,q,r]
    let R := 3*b*c*d*e*q*r
    let P := 3*b*c*d*e
    let D := 4*(b-1)*(c-1)*(d-1)*(e-1)
    P*q*r = D*(q-1)*(r-1)+3 →
    (∀ x ∈ ps, 2≤exp x) → (∀ x ∈ ps, 2*R≤x^(exp x)) →
    (∀ p ∈ ps, (3:ℚ) < (ps.map (fun (x : ℕ) => (R:ℚ)/(x:ℚ)^(exp x))).sum +
      ((p-1:ℕ):ℚ)*((R:ℚ)/(p:ℚ)^(exp p))) → False := by
  intro ps R P D hgap hexp hW herr
  let s := config b c d e
  have hD : 3 < D*(q-1) := by
    have hbp := Nat.sub_pos_of_lt pb.one_lt
    have hcp := Nat.sub_pos_of_lt pc.one_lt
    have hdp := Nat.sub_pos_of_lt pd.one_lt
    have hep := Nat.sub_pos_of_lt pe.one_lt
    have hqp := Nat.sub_pos_of_lt pq.one_lt
    have hpos : 0 < (b-1)*(c-1)*(d-1)*(e-1)*(q-1) := by positivity
    dsimp [D]
    nlinarith only [hpos]
  have hP : 3≤P := by
    have hpos : 0 < b*c*d*e := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pb.pos pc.pos) pd.pos) pe.pos
    dsimp [P]
    nlinarith only [hpos]
  obtain ⟨hL,hU,_⟩ := recover_tail P D q r 3 (by decide) hD pq.pos hqr hgap
  have hPD : P<D := by
    by_contra! h
    have := Nat.sub_eq_zero_of_le h
    rw [this,Nat.div_zero] at hU
    omega
  have hval : r=partner s q := recover_right P D q r hP hPD pq.pos hqr hL hgap
  have hprime (p : ℕ) (hp : p∈ps) : 2≤p := by
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hsizes (p : ℕ) (hp : p ∈ s.fixedPrimes++[q,r]) : 2≤p ∧ 2≤exp p ∧ 2*(s.P*q*r)≤p^(exp p) :=
    ⟨hprime p hp,hexp p hp,hW p hp⟩
  have hodd := pq.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hodd
  have hstart : firstIndex s≤j := by
    change (max e (D/(D-P))+1)/2≤j
    omega
  have hend : j<endIndex s := by
    change j < (2*D/(D-P)+1)/2
    omega
  have hpoint := runBlock_sound s 40 (firstIndex s) (endIndex s-firstIndex s) j hstart
    (by omega) hcheck (by
      intro a z ha hz haj hjz
      have hraw : s.D < s.t*(2*a+1) := by
        change (max e (D/(D-P))+1)/2≤a at ha
        have hlow : D/(D-P)<2*a+1 := by omega
        have h := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hPD)).mp hlow
        change D < (D-P)*(2*a+1)
        simpa only [Nat.mul_comm] using h
      exact prune_false s q r (2*a+1) (2*z+1) exp (by omega) hraw (by omega) (by omega)
        pr.pos hval hsizes herr)
  rw [←hj] at hpoint
  rw [point_false s q r pq pr hqr hval hgap] at hpoint
  contradiction

end OddPerfectResearch.PrimitiveRadical.SevenInterval

open scoped BigOperators

namespace OddPerfectResearch.PrimitiveRadical

/-- The remaining finite elimination problem for a seven-prime support.
The variable `exp x` is the exponent of the shifted component, one more than
the exponent of `x` in the underlying integer. -/
def SevenEliminator : Prop :=
  ∀ (b c d e q r : ℕ) (exp : ℕ → ℕ),
    b.Prime → c.Prime → d.Prime → e.Prime → q.Prime → r.Prime →
    3 < b → b < c → c < d → d < e → e < q → q < r →
    let ps : List ℕ := [3,b,c,d,e,q,r]
    let R := 3*b*c*d*e*q*r
    let P := 3*b*c*d*e
    let D := 4*(b-1)*(c-1)*(d-1)*(e-1)
    P*q*r = D*(q-1)*(r-1)+3 →
    (∀ x ∈ ps, 2 ≤ exp x) →
    (∀ x ∈ ps, 2*R ≤ x^(exp x)) →
    (∀ p ∈ ps, (3:ℚ) < (ps.map (fun x : ℕ => (R:ℚ)/(x:ℚ)^(exp x))).sum +
      ((p-1:ℕ):ℚ) * ((R:ℚ)/(p:ℚ)^(exp p))) →
    False

/-- The radical conclusion for seven distinct prime factors follows from the
explicit eliminator, with the original primitive nondeficiency hypotheses. -/
theorem seven_prime_case_of_eliminator (elim : SevenEliminator) (n : ℕ) (hn : 0<n)
    (hcard : n.primeFactors.card=7) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  classical
  by_cases hnotthree : ¬ 3 ∣ n
  · exact seven_prime_case_of_not_three_dvd n hn hcard hnotthree hnd hprimitive
  have hthree : 3 ∣ n := Classical.not_not.mp hnotthree
  rcases Nat.even_or_odd n with heven | hodd
  · exact even_case n hn (even_iff_two_dvd.mp heven) hnd hprimitive
  by_contra! hall
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hthree,hn.ne'⟩
  let f := n.primeFactors.orderEmbOfFin hcard
  have hf (i : Fin 7) : f i ∈ n.primeFactors := n.primeFactors.orderEmbOfFin_mem hcard i
  have hp (i : Fin 7) : (f i).Prime := Nat.prime_of_mem_primeFactors (hf i)
  have hzero : f 0 = 3 := by
    have hu : f 0 ≤ 3 := by
      calc f 0 = n.primeFactors.min' ⟨3,h3⟩ := Finset.orderEmbOfFin_zero hcard (by decide)
           _ ≤ 3 := Finset.min'_le _ 3 h3
    have hl := (hp 0).two_le
    obtain ⟨k,hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hf 0))
    omega
  let ps : List ℕ := [3,f 1,f 2,f 3,f 4,f 5,f 6]
  let R := 3 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6
  have hmem (x : ℕ) (hx : x ∈ ps) : x ∈ n.primeFactors := by
    simp [ps] at hx
    rcases hx with h | h | h | h | h | h | h <;> subst x <;>
      first | exact h3 | exact hf 1 | exact hf 2 | exact hf 3 |
        exact hf 4 | exact hf 5 | exact hf 6
  have hprod (u : ℕ → ℕ) : n.primeFactors.prod u = (ps.map u).prod := by
    calc
      _ = (Finset.univ.image f).prod u := by rw [n.primeFactors.image_orderEmbOfFin_univ hcard]
      _ = ∏ i : Fin 7, u (f i) := Finset.prod_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.prod_univ_succ, ps, hzero]
  have hsum (u : ℕ → ℚ) : n.primeFactors.sum u = (ps.map u).sum := by
    calc
      _ = (Finset.univ.image f).sum u := by rw [n.primeFactors.image_orderEmbOfFin_univ hcard]
      _ = ∑ i : Fin 7, u (f i) := Finset.sum_image (fun _ _ _ _ h => f.injective h)
      _ = _ := by simp [Fin.sum_univ_succ, ps, hzero]
  have hR : n.primeFactors.prod id = R := by simpa [ps, R, mul_assoc] using hprod id
  have hF : 2*(∏ x ∈ n.primeFactors, (x-1)) =
      4*(f 1-1)*(f 2-1)*(f 3-1)*(f 4-1)*(f 5-1)*(f 6-1) := by
    rw [hprod]
    simp [ps]
    ring
  obtain ⟨hfr,hshort⟩ := counterexample_gap n 3 hn h3 hnd hprimitive hall
  have hoddgap := odd_radical_gap n hodd hfr
  have hnotone := SevenFermat.gap_ne_one_of_three_mem n.primeFactors h3
    (fun _ hx => Nat.prime_of_mem_primeFactors hx)
  rw [hcard] at hshort
  have hgap : n.primeFactors.prod id - 2*(∏ x ∈ n.primeFactors, (x-1)) = 3 := by
    obtain ⟨k,hk⟩ := hoddgap
    omega
  have hEq : R = 4*(f 1-1)*(f 2-1)*(f 3-1)*(f 4-1)*(f 5-1)*(f 6-1)+3 := by
    rw [←hR, ←hF]
    omega
  apply elim (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (fun x => n.factorization x+1)
    (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6)
    (hzero ▸ f.strictMono (by decide : (0:Fin 7)<1))
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) (f.strictMono (by decide)) hEq
  · intro x hx
    have hxS := hmem x hx
    have hpos := (Nat.prime_of_mem_primeFactors hxS).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hxS)
    omega
  · intro x hx
    simpa only [hR] using hall x (hmem x hx)
  · intro p hpp
    have hpS := hmem p hpp
    have h := counterexample_gap_split n p hn hpS hnd hprimitive hall
    let E (x : ℕ) := ((n.primeFactors.prod id:ℕ):ℚ)/(x:ℚ)^(n.factorization x+1)
    change ((n.primeFactors.prod id-2*(∏ x ∈ n.primeFactors, (x-1)):ℕ):ℚ) <
      (∑ x ∈ n.primeFactors, E x) + ((p:ℚ)-1)*E p at h
    rw [hgap, hsum E] at h
    have hcast : ((p-1:ℕ):ℚ) = (p:ℚ)-1 := by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hpS).one_le, Nat.cast_one]
    change (3:ℚ) < (ps.map (fun x : ℕ => (R:ℚ)/(x:ℚ)^(n.factorization x+1))).sum +
      ((p-1:ℕ):ℚ)*((R:ℚ)/(p:ℚ)^(n.factorization p+1))
    simpa only [E, hR, hcast, Nat.cast_ofNat] using h

/-- Conditional seven-prime extension of the bound for at most six primes. -/
theorem at_most_seven_prime_case_of_eliminator (elim : SevenEliminator) (n : ℕ) (hn : 0<n)
    (hcard : n.primeFactors.card ≤ 7) (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id := by
  by_cases h7 : n.primeFactors.card = 7
  · exact seven_prime_case_of_eliminator elim n hn h7 hnd hprimitive
  · exact at_most_six_prime_case n hn (by omega) hnd hprimitive

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical

/-- Every exact seven-prime completion appears in the finite prefix table,
and the interval certificate rules out every completion of a checked row. -/
theorem seven_eliminator_of_coverage
    (covered : ∀ b c d e : ℕ, (b,c,d,e) ∈ SevenPrefixes.prefixes →
      SevenInterval.checked b c d e = true) : SevenEliminator := by
  intro b c d e q r exp pb pc pd pe pq pr hb hbc hcd hde heq hqr ps R P D hgap he hw herr
  have hmem := SevenPrefixes.mem_prefixes b c d e q r pb pc pd pe pq pr hb hbc hcd hde heq hqr hgap
  exact SevenInterval.checked_impossible b c d e q r exp pb pc pd pe pq pr hb hbc hcd hde heq hqr
    (covered b c d e hmem) hgap he hw herr

end OddPerfectResearch.PrimitiveRadical

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixGroups

open SevenPrefixes

def preP (b c d : ℕ) := 3*b*c*d
def preD (b c d : ℕ) := 4*(b-1)*(c-1)*(d-1)

def lower (b c d : ℕ) := max (d+1) (preD b c d/(preD b c d-preP b c d)+1)
def upper (b c d : ℕ) := 3*preD b c d/(preD b c d-preP b c d)+1

/-- The decision predicate at the fifth prime, excluding its numeric range. -/
def eligible (b c d e : ℕ) : Bool :=
  let P := preP b c d
  let D := preD b c d
  d < e && P*e < D*(e-1) && Nat.gcd (P*e) (D*(e-1)) ∣ 3 &&
    D*(e-1)^3 < P*e^3 && e.Prime && e < 2*(D*(e-1))/(D*(e-1)-P*e)

/-- The product of all primes at most 443. Its divisibility into 443! suffices
for the one-way sieve used in the interval checks. -/
private def wheelMod : ℕ := 106799349783510324633088196370154963001649294985563231205816767298822135097700082617263814630462281610668318462376243299771362029792038518622755267843677086440779983634954128409675690

private theorem wheel_dvd : wheelMod ∣ (443:ℕ).factorial := by decide +kernel

private def wheel (e : ℕ) : Bool :=
  if e ≤ 23 then decide e.Prime else
    (e.gcd 223092870 == 1) && (e ≤ 443 || e.gcd wheelMod == 1)

private theorem wheel_of_prime {e : ℕ} (hp : e.Prime) : wheel e = true := by
  unfold wheel
  split
  · exact decide_eq_true hp
  · rename_i h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    refine ⟨hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp (hd.trans
      (by decide +kernel : 223092870 ∣ (23:ℕ).factorial)))),?_⟩
    by_cases h' : e ≤ 443
    · exact Or.inl h'
    · exact Or.inr (hp.coprime_iff_not_dvd.mpr
        (fun hd => h' (hp.dvd_factorial.mp (hd.trans wheel_dvd))))

private def sieveAt (b c d P D e : ℕ) : Bool :=
  wheel e && (¬b∣e-1 ∨ b∣3) && (¬c∣e-1 ∨ c∣3) && (¬d∣e-1 ∨ d∣3) &&
    D*(e-1)^3 < P*e^3 && e < 2*(D*(e-1))/(D*(e-1)-P*e)

/-- A fifth-prime sieve that records the individual forbidden residues of each
already selected factor. -/
def screened (b c d : ℕ) := sieveAt b c d (preP b c d) (preD b c d)

private theorem residue_of_gcd {p P D e : ℕ} (hp : p ∣ P)
    (h : Nat.gcd (P*e) (D*(e-1)) ∣ 3) : ¬p∣e-1 ∨ p∣3 := by
  by_cases hd : p∣e-1
  · exact Or.inr ((Nat.dvd_gcd (dvd_mul_of_dvd_left hp e) (dvd_mul_of_dvd_right hd D)).trans h)
  · exact Or.inl hd

private theorem screened_of_eligible {b c d e : ℕ} (he : eligible b c d e = true) :
    screened b c d e = true := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at he
  simp only [screened,sieveAt,Bool.and_eq_true,decide_eq_true_eq]
  have hb : b∣preP b c d := ⟨3*c*d,by unfold preP; ring⟩
  have hc : c∣preP b c d := ⟨3*b*d,by unfold preP; ring⟩
  have hd : d∣preP b c d := ⟨3*b*c,by unfold preP; ring⟩
  exact ⟨⟨⟨⟨⟨wheel_of_prime he.1.2,residue_of_gcd hb he.1.1.1.2⟩,
    residue_of_gcd hc he.1.1.1.2⟩,residue_of_gcd hd he.1.1.1.2⟩,he.1.1.2⟩,he.2⟩

def fastOptions (P D last rem : ℕ) : List ℕ :=
  (List.range (rem*D/(D-P)+1)).filter fun p =>
    last < p && P*p < D*(p-1) && Nat.gcd (P*p) (D*(p-1)) ∣ 3 &&
      D*(p-1)^rem < P*p^rem && wheel p

private theorem mem_fastOptions {P D last rem p : ℕ} (h : p ∈ options P D last rem) :
    p ∈ fastOptions P D last rem := by
  obtain ⟨hp,ht⟩ := List.mem_filter.mp h
  obtain ⟨hkeep,hprime⟩ := Bool.and_eq_true_iff.mp ht
  exact List.mem_filter.mpr ⟨hp,Bool.and_eq_true_iff.mpr
    ⟨hkeep,wheel_of_prime (of_decide_eq_true hprime)⟩⟩

def groupKeys : List (ℕ × ℕ × ℕ) :=
  (fastOptions 3 4 3 6).flatMap fun b =>
    (fastOptions (3*b) (4*(b-1)) b 5).flatMap fun c =>
      (fastOptions (3*b*c) (4*(b-1)*(c-1)) c 4).map fun d => (b,c,d)

private theorem strict_floor {P D e : ℕ} (he : 0 < e) (h : P*e < D*(e-1)) :
    D/(D-P) < e := by
  have hpd : P < D := Nat.lt_of_mul_lt_mul_right (h.trans_le (Nat.mul_le_mul_left D (Nat.sub_le e 1)))
  have hmul : D*(e-1)+D=D*e := by
    calc D*(e-1)+D=D*((e-1)+1) := by ring
         _=D*e := by rw [Nat.sub_add_cancel he]
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hpd)).mpr
  rw [mul_comm e, Nat.sub_mul]
  omega

theorem prefix_data {b c d e : ℕ} (h : (b,c,d,e) ∈ prefixes) :
    (b,c,d) ∈ groupKeys ∧ lower b c d ≤ e ∧ e < upper b c d ∧ eligible b c d e = true := by
  obtain ⟨b',hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c',hc,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d',hd,h⟩ := List.mem_flatMap.mp h
  obtain ⟨e',he,heq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := heq
  have hkey : (b',c',d') ∈ groupKeys := List.mem_flatMap.mpr ⟨b',mem_fastOptions hb,
      List.mem_flatMap.mpr ⟨c',mem_fastOptions hc,List.mem_map.mpr ⟨d',mem_fastOptions hd,rfl⟩⟩⟩
  have hh : e' < upper b' c' d' ∧ eligible b' c' d' e' = true := by
    have hz := List.mem_filter.mp he
    have ho := List.mem_filter.mp hz.1
    exact ⟨List.mem_range.mp ho.1,Bool.and_eq_true_iff.mpr ⟨ho.2,hz.2⟩⟩
  have hparts := hh.2
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at hparts
  have hde : d'<e' := hparts.1.1.1.1.1
  have hproper : preP b' c' d'*e'<preD b' c' d'*(e'-1) := hparts.1.1.1.1.2
  exact ⟨hkey,max_le (by omega) (strict_floor (by omega) hproper),hh⟩

/-- Natural numbers in one half-open interval satisfying the fifth-prime filter. -/
def slice (b c d lo hi : ℕ) : List ℕ :=
  ((List.range (hi-lo)).map (lo+·)).filter (screened b c d)

/-- Every eligible number in the interval passes the check. -/
def Span (b c d : ℕ) (test : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ e, lo ≤ e → e < hi → eligible b c d e = true → test e = true

theorem span_leaf {b c d lo hi : ℕ} {test : ℕ → Bool} {nums : List ℕ}
    (hnums : slice b c d lo hi = nums) (hgood : nums.all test = true) :
    Span b c d test lo hi := by
  intro e hl hr he
  apply List.all_eq_true.mp hgood e
  rw [←hnums]
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨e-lo,List.mem_range.mpr (by omega),by omega⟩,screened_of_eligible he⟩

theorem span_join {b c d lo mid hi : ℕ} {test : ℕ → Bool}
    (left : Span b c d test lo mid) (right : Span b c d test mid hi) :
    Span b c d test lo hi := by
  intro e hlo hhi he
  by_cases h : e < mid
  · exact left e hlo h he
  · exact right e (by omega) hhi he

theorem span_empty {b c d lo hi : ℕ} {test : ℕ → Bool} (h : hi ≤ lo) :
    Span b c d test lo hi := by
  intro e hlo hhi
  omega

abbrev Test := ℕ → ℕ → ℕ → ℕ → Bool

structure GroupCertificate (test : Test) where
  b : ℕ
  c : ℕ
  d : ℕ
  ok : Span b c d (test b c d) (lower b c d) (upper b c d)

def GroupCertificate.key {test : Test} (g : GroupCertificate test) := (g.b,g.c,g.d)

theorem all_of_group_certificates {test : Test} (gs : List (GroupCertificate test))
    (keys : groupKeys = gs.map GroupCertificate.key) {b c d e : ℕ}
    (h : (b,c,d,e) ∈ prefixes) : test b c d e = true := by
  obtain ⟨hm,hlo,hhi,hguard⟩ := prefix_data h
  rw [keys] at hm
  obtain ⟨⟨b',c',d',ok⟩,_,hk⟩ := List.mem_map.mp hm
  simp only [GroupCertificate.key,Prod.mk.injEq] at hk
  obtain ⟨rfl,rfl,rfl⟩ := hk
  exact ok e hlo hhi hguard


end OddPerfectResearch.PrimitiveRadical.SevenPrefixGroups

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixKeys

open SevenPrefixGroups

open SevenPrefixes

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

private def dRows (b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (fastOptions (3*b*c) (4*(b-1)*(c-1)) c 4).map fun d => (b,c,d)

private def cRows (b : ℕ) : List (ℕ × ℕ × ℕ) :=
  (fastOptions (3*b) (4*(b-1)) b 5).flatMap fun c => dRows b c

def keys : List (ℕ × ℕ × ℕ) :=
  [(5,17,257),(5,17,263),(5,17,269),(5,17,277),(5,17,283),(5,17,293),(5,17,313),(5,17,317),(5,17,337),(5,17,347),(5,17,349),(5,17,353),(5,17,359),(5,17,367),(5,17,373),(5,17,379),(5,17,383),(5,17,389),(5,17,397),(5,17,419),(5,17,433),(5,17,439),(5,17,449),(5,17,457),(5,17,463),(5,17,467),(5,17,479),(5,17,487),(5,17,499),(5,17,503),(5,17,509),(5,17,523),(5,17,547),(5,17,557),(5,17,563),(5,17,569),(5,17,577),(5,17,587),(5,17,593),(5,17,599),(5,17,607),(5,17,617),(5,17,619),(5,17,643),(5,17,653),(5,17,659),(5,17,673),(5,17,677),(5,17,683),(5,17,709),(5,17,719),(5,17,727),(5,17,733),(5,17,739),(5,17,743),(5,17,757),(5,17,769),(5,17,773),(5,17,787),(5,17,797),(5,17,809),(5,17,823),(5,17,827),(5,17,829),(5,17,839),(5,17,853),(5,17,857),(5,17,859),(5,17,863),(5,17,877),(5,17,883),(5,17,887),(5,17,907),(5,17,929),(5,17,937),(5,17,947),(5,17,967),(5,17,977),(5,17,983),(5,17,997),(5,17,1009),(5,17,1013),(5,17,1019),(5,19,97),(5,19,103),(5,19,107),(5,19,109),(5,19,113),(5,19,127),(5,19,137),(5,19,139),(5,19,149),(5,19,157),(5,19,163),(5,19,167),(5,19,173),(5,19,179),(5,19,193),(5,19,197),(5,19,199),(5,19,223),(5,19,227),(5,19,233),(5,19,239),(5,19,257),(5,19,263),(5,19,269),(5,19,277),(5,19,283),(5,19,293),(5,19,307),(5,19,313),(5,19,317),(5,19,337),(5,19,347),(5,19,349),(5,19,353),(5,19,359),(5,19,367),(5,19,373),(5,19,379),(5,23,53),(5,23,59),(5,23,67),(5,23,73),(5,23,79),(5,23,83),(5,23,89),(5,23,97),(5,23,103),(5,23,107),(5,23,109),(5,23,113),(5,23,127),(5,23,137),(5,23,149),(5,23,157),(5,23,163),(5,23,167),(5,23,173),(5,23,179),(5,23,193),(5,23,197),(5,23,199),(5,29,37),(5,29,43),(5,29,47),(5,29,53),(5,29,67),(5,29,73),(5,29,79),(5,29,83),(5,29,89),(5,29,97),(5,29,103),(5,29,107),(5,29,109),(5,29,113),(5,29,127),(5,37,43),(5,37,47),(5,37,53),(5,37,59),(5,37,67),(5,37,73),(5,37,79),(5,37,83),(5,37,89),(5,37,97),(5,37,103),(5,37,107),(5,43,47),(5,43,53),(5,43,59),(5,43,67),(5,43,73),(5,43,79),(5,43,83),(5,43,89),(5,43,97),(5,47,53),(5,47,59),(5,47,67),(5,47,73),(5,47,79),(5,47,83),(5,47,89),(5,53,59),(5,53,67),(5,53,73),(5,53,79),(5,53,83),(5,59,67),(5,59,73),(5,59,79),(5,59,83),(5,67,73),(5,67,79),(5,73,79),(7,11,31),(7,11,37),(7,11,41),(7,11,47),(7,11,53),(7,11,59),(7,11,61),(7,11,73),(7,11,79),(7,11,83),(7,11,97),(7,11,101),(7,11,103),(7,13,23),(7,13,31),(7,13,37),(7,13,41),(7,13,47),(7,13,59),(7,13,61),(7,13,67),(7,13,73),(7,17,19),(7,17,23),(7,17,31),(7,17,37),(7,17,41),(7,17,47),(7,17,53),(7,19,23),(7,19,31),(7,19,37),(7,19,41),(7,19,47),(7,23,31),(7,23,37),(7,23,41),(7,31,37),(11,13,17),(11,13,19),(11,13,29),(11,13,31),(11,17,19),(11,17,29),(11,19,29),(13,17,19),(13,17,23),(13,19,23),(17,19,23)]

private theorem bs : fastOptions 3 4 3 6 = [5,7,11,13,17,19] := by decide +kernel

private theorem cNums5 : fastOptions (3*5) (4*(5-1)) 5 5 = [17,19,23,29,37,43,47,53,59,67,73] := by decide +kernel
private theorem d5_17 : dRows 5 17 = [(5,17,257),(5,17,263),(5,17,269),(5,17,277),(5,17,283),(5,17,293),(5,17,313),(5,17,317),(5,17,337),(5,17,347),(5,17,349),(5,17,353),(5,17,359),(5,17,367),(5,17,373),(5,17,379),(5,17,383),(5,17,389),(5,17,397),(5,17,419),(5,17,433),(5,17,439),(5,17,449),(5,17,457),(5,17,463),(5,17,467),(5,17,479),(5,17,487),(5,17,499),(5,17,503),(5,17,509),(5,17,523),(5,17,547),(5,17,557),(5,17,563),(5,17,569),(5,17,577),(5,17,587),(5,17,593),(5,17,599),(5,17,607),(5,17,617),(5,17,619),(5,17,643),(5,17,653),(5,17,659),(5,17,673),(5,17,677),(5,17,683),(5,17,709),(5,17,719),(5,17,727),(5,17,733),(5,17,739),(5,17,743),(5,17,757),(5,17,769),(5,17,773),(5,17,787),(5,17,797),(5,17,809),(5,17,823),(5,17,827),(5,17,829),(5,17,839),(5,17,853),(5,17,857),(5,17,859),(5,17,863),(5,17,877),(5,17,883),(5,17,887),(5,17,907),(5,17,929),(5,17,937),(5,17,947),(5,17,967),(5,17,977),(5,17,983),(5,17,997),(5,17,1009),(5,17,1013),(5,17,1019)] := by decide +kernel
private theorem d5_19 : dRows 5 19 = [(5,19,97),(5,19,103),(5,19,107),(5,19,109),(5,19,113),(5,19,127),(5,19,137),(5,19,139),(5,19,149),(5,19,157),(5,19,163),(5,19,167),(5,19,173),(5,19,179),(5,19,193),(5,19,197),(5,19,199),(5,19,223),(5,19,227),(5,19,233),(5,19,239),(5,19,257),(5,19,263),(5,19,269),(5,19,277),(5,19,283),(5,19,293),(5,19,307),(5,19,313),(5,19,317),(5,19,337),(5,19,347),(5,19,349),(5,19,353),(5,19,359),(5,19,367),(5,19,373),(5,19,379)] := by decide +kernel
private theorem d5_23 : dRows 5 23 = [(5,23,53),(5,23,59),(5,23,67),(5,23,73),(5,23,79),(5,23,83),(5,23,89),(5,23,97),(5,23,103),(5,23,107),(5,23,109),(5,23,113),(5,23,127),(5,23,137),(5,23,149),(5,23,157),(5,23,163),(5,23,167),(5,23,173),(5,23,179),(5,23,193),(5,23,197),(5,23,199)] := by decide +kernel
private theorem d5_29 : dRows 5 29 = [(5,29,37),(5,29,43),(5,29,47),(5,29,53),(5,29,67),(5,29,73),(5,29,79),(5,29,83),(5,29,89),(5,29,97),(5,29,103),(5,29,107),(5,29,109),(5,29,113),(5,29,127)] := by decide +kernel
private theorem d5_37 : dRows 5 37 = [(5,37,43),(5,37,47),(5,37,53),(5,37,59),(5,37,67),(5,37,73),(5,37,79),(5,37,83),(5,37,89),(5,37,97),(5,37,103),(5,37,107)] := by decide +kernel
private theorem d5_43 : dRows 5 43 = [(5,43,47),(5,43,53),(5,43,59),(5,43,67),(5,43,73),(5,43,79),(5,43,83),(5,43,89),(5,43,97)] := by decide +kernel
private theorem d5_47 : dRows 5 47 = [(5,47,53),(5,47,59),(5,47,67),(5,47,73),(5,47,79),(5,47,83),(5,47,89)] := by decide +kernel
private theorem d5_53 : dRows 5 53 = [(5,53,59),(5,53,67),(5,53,73),(5,53,79),(5,53,83)] := by decide +kernel
private theorem d5_59 : dRows 5 59 = [(5,59,67),(5,59,73),(5,59,79),(5,59,83)] := by decide +kernel
private theorem d5_67 : dRows 5 67 = [(5,67,73),(5,67,79)] := by decide +kernel
private theorem d5_73 : dRows 5 73 = [(5,73,79)] := by decide +kernel
private theorem c5 : cRows 5 = [(5,17,257),(5,17,263),(5,17,269),(5,17,277),(5,17,283),(5,17,293),(5,17,313),(5,17,317),(5,17,337),(5,17,347),(5,17,349),(5,17,353),(5,17,359),(5,17,367),(5,17,373),(5,17,379),(5,17,383),(5,17,389),(5,17,397),(5,17,419),(5,17,433),(5,17,439),(5,17,449),(5,17,457),(5,17,463),(5,17,467),(5,17,479),(5,17,487),(5,17,499),(5,17,503),(5,17,509),(5,17,523),(5,17,547),(5,17,557),(5,17,563),(5,17,569),(5,17,577),(5,17,587),(5,17,593),(5,17,599),(5,17,607),(5,17,617),(5,17,619),(5,17,643),(5,17,653),(5,17,659),(5,17,673),(5,17,677),(5,17,683),(5,17,709),(5,17,719),(5,17,727),(5,17,733),(5,17,739),(5,17,743),(5,17,757),(5,17,769),(5,17,773),(5,17,787),(5,17,797),(5,17,809),(5,17,823),(5,17,827),(5,17,829),(5,17,839),(5,17,853),(5,17,857),(5,17,859),(5,17,863),(5,17,877),(5,17,883),(5,17,887),(5,17,907),(5,17,929),(5,17,937),(5,17,947),(5,17,967),(5,17,977),(5,17,983),(5,17,997),(5,17,1009),(5,17,1013),(5,17,1019),(5,19,97),(5,19,103),(5,19,107),(5,19,109),(5,19,113),(5,19,127),(5,19,137),(5,19,139),(5,19,149),(5,19,157),(5,19,163),(5,19,167),(5,19,173),(5,19,179),(5,19,193),(5,19,197),(5,19,199),(5,19,223),(5,19,227),(5,19,233),(5,19,239),(5,19,257),(5,19,263),(5,19,269),(5,19,277),(5,19,283),(5,19,293),(5,19,307),(5,19,313),(5,19,317),(5,19,337),(5,19,347),(5,19,349),(5,19,353),(5,19,359),(5,19,367),(5,19,373),(5,19,379),(5,23,53),(5,23,59),(5,23,67),(5,23,73),(5,23,79),(5,23,83),(5,23,89),(5,23,97),(5,23,103),(5,23,107),(5,23,109),(5,23,113),(5,23,127),(5,23,137),(5,23,149),(5,23,157),(5,23,163),(5,23,167),(5,23,173),(5,23,179),(5,23,193),(5,23,197),(5,23,199),(5,29,37),(5,29,43),(5,29,47),(5,29,53),(5,29,67),(5,29,73),(5,29,79),(5,29,83),(5,29,89),(5,29,97),(5,29,103),(5,29,107),(5,29,109),(5,29,113),(5,29,127),(5,37,43),(5,37,47),(5,37,53),(5,37,59),(5,37,67),(5,37,73),(5,37,79),(5,37,83),(5,37,89),(5,37,97),(5,37,103),(5,37,107),(5,43,47),(5,43,53),(5,43,59),(5,43,67),(5,43,73),(5,43,79),(5,43,83),(5,43,89),(5,43,97),(5,47,53),(5,47,59),(5,47,67),(5,47,73),(5,47,79),(5,47,83),(5,47,89),(5,53,59),(5,53,67),(5,53,73),(5,53,79),(5,53,83),(5,59,67),(5,59,73),(5,59,79),(5,59,83),(5,67,73),(5,67,79),(5,73,79)] := by
  simp only [cRows,cNums5,List.flatMap_cons,List.flatMap_nil,d5_17,d5_19,d5_23,d5_29,d5_37,d5_43,d5_47,d5_53,d5_59,d5_67,d5_73]
  rfl

private theorem cNums7 : fastOptions (3*7) (4*(7-1)) 7 5 = [11,13,17,19,23,31,37] := by decide +kernel
private theorem d7_11 : dRows 7 11 = [(7,11,31),(7,11,37),(7,11,41),(7,11,47),(7,11,53),(7,11,59),(7,11,61),(7,11,73),(7,11,79),(7,11,83),(7,11,97),(7,11,101),(7,11,103)] := by decide +kernel
private theorem d7_13 : dRows 7 13 = [(7,13,23),(7,13,31),(7,13,37),(7,13,41),(7,13,47),(7,13,59),(7,13,61),(7,13,67),(7,13,73)] := by decide +kernel
private theorem d7_17 : dRows 7 17 = [(7,17,19),(7,17,23),(7,17,31),(7,17,37),(7,17,41),(7,17,47),(7,17,53)] := by decide +kernel
private theorem d7_19 : dRows 7 19 = [(7,19,23),(7,19,31),(7,19,37),(7,19,41),(7,19,47)] := by decide +kernel
private theorem d7_23 : dRows 7 23 = [(7,23,31),(7,23,37),(7,23,41)] := by decide +kernel
private theorem d7_31 : dRows 7 31 = [(7,31,37)] := by decide +kernel
private theorem d7_37 : dRows 7 37 = [] := by decide +kernel
private theorem c7 : cRows 7 = [(7,11,31),(7,11,37),(7,11,41),(7,11,47),(7,11,53),(7,11,59),(7,11,61),(7,11,73),(7,11,79),(7,11,83),(7,11,97),(7,11,101),(7,11,103),(7,13,23),(7,13,31),(7,13,37),(7,13,41),(7,13,47),(7,13,59),(7,13,61),(7,13,67),(7,13,73),(7,17,19),(7,17,23),(7,17,31),(7,17,37),(7,17,41),(7,17,47),(7,17,53),(7,19,23),(7,19,31),(7,19,37),(7,19,41),(7,19,47),(7,23,31),(7,23,37),(7,23,41),(7,31,37)] := by
  simp only [cRows,cNums7,List.flatMap_cons,List.flatMap_nil,d7_11,d7_13,d7_17,d7_19,d7_23,d7_31,d7_37]
  rfl

private theorem cNums11 : fastOptions (3*11) (4*(11-1)) 11 5 = [13,17,19] := by decide +kernel
private theorem d11_13 : dRows 11 13 = [(11,13,17),(11,13,19),(11,13,29),(11,13,31)] := by decide +kernel
private theorem d11_17 : dRows 11 17 = [(11,17,19),(11,17,29)] := by decide +kernel
private theorem d11_19 : dRows 11 19 = [(11,19,29)] := by decide +kernel
private theorem c11 : cRows 11 = [(11,13,17),(11,13,19),(11,13,29),(11,13,31),(11,17,19),(11,17,29),(11,19,29)] := by
  simp only [cRows,cNums11,List.flatMap_cons,List.flatMap_nil,d11_13,d11_17,d11_19]
  rfl

private theorem cNums13 : fastOptions (3*13) (4*(13-1)) 13 5 = [17,19,23] := by decide +kernel
private theorem d13_17 : dRows 13 17 = [(13,17,19),(13,17,23)] := by decide +kernel
private theorem d13_19 : dRows 13 19 = [(13,19,23)] := by decide +kernel
private theorem d13_23 : dRows 13 23 = [] := by decide +kernel
private theorem c13 : cRows 13 = [(13,17,19),(13,17,23),(13,19,23)] := by
  simp only [cRows,cNums13,List.flatMap_cons,List.flatMap_nil,d13_17,d13_19,d13_23]
  rfl

private theorem cNums17 : fastOptions (3*17) (4*(17-1)) 17 5 = [19] := by decide +kernel
private theorem d17_19 : dRows 17 19 = [(17,19,23)] := by decide +kernel
private theorem c17 : cRows 17 = [(17,19,23)] := by
  simp only [cRows,cNums17,List.flatMap_cons,List.flatMap_nil,d17_19]
  rfl

private theorem cNums19 : fastOptions (3*19) (4*(19-1)) 19 5 = [] := by decide +kernel
private theorem c19 : cRows 19 = [] := by
  simp only [cRows,cNums19,List.flatMap_nil]

theorem keys_eq : groupKeys = keys := by
  change (fastOptions 3 4 3 6).flatMap cRows = keys
  simp only [bs,List.flatMap_cons,List.flatMap_nil,c5,c7,c11,c13,c17,c19]
  rfl


end OddPerfectResearch.PrimitiveRadical.SevenPrefixKeys

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixNumbers

def s00000 : List ℕ := [65537,65539,65543,65557,65563,65579,65599,65609,65617,65629,65633,65647,65657,65677,65687,65699,65707,65713,65717,65719,65729,65777,65789]
def s00001 : List ℕ := [65809,65827,65837,65839,65843,65867,65899,65929,65957,65963,65983,65993,66037,66047]
def s00002 : List ℕ := [66067,66083,66089,66103,66107,66109,66137,66169,66173,66179,66239,66293]
def s00003 : List ℕ := [66337,66343,66347,66359,66373,66377,66383,66413,66449,66457,66463,66467,66499,66509,66523,66529,66533,66553]
def s00004 : List ℕ := [66569,66587,66593,66617,66629,66643,66653,66683,66697,66713,66733,66739,66749,66763,66797,66809]
def s00005 : List ℕ := [66853,66863,66877,66883,66889,66919,66923,66943,66949,66959,66973,66977,67003,67033,67043,67057]
def s00006 : List ℕ := [67073,67079,67103,67129,67139,67153,67157,67169,67187,67189,67213,67217,67247,67273,67289,67307]
def s00007 : List ℕ := [67339,67343,67349,67369,67399,67409,67427,67429,67433,67447,67453,67477,67489,67493,67499,67523,67537,67547,67567,67577,67579]
def s00008 : List ℕ := [67589,67607,67619,67679,67699,67709,67723,67733,67757,67759,67777,67783,67789,67807,67819,67829]
def s00009 : List ℕ := [67843,67853,67867,67883,67927,67939,67943,67957,67979,67987,67993,68023,68053,68059,68087]
def s00010 : List ℕ := [68099,68113,68147,68207,68209,68213,68219,68227,68279,68329]
def s00011 : List ℕ := [68389,68399,68437,68447,68449,68473,68483,68489,68507,68539,68543,68567,68597]
def s00012 : List ℕ := [68633,68639,68659,68669,68683,68687,68699,68713,68729,68737,68743,68767,68777,68813,68819,68863]
def s00013 : List ℕ := [68879,68897,68899,68903,68909,68917,68927,68947,68963,68993,69019,69029,69067,69073,69109,69119]
def s00014 : List ℕ := [69127,69143,69149,69163,69193,69197,69203,69233,69239,69247,69257,69263,69313,69317,69337]
def s00015 : List ℕ := [69379,69383,69389,69403,69427,69439,69457,69467,69473,69493,69499,69539,69557,69593,69623]
def s00016 : List ℕ := [69653,69677,69697,69709,69737,69739,69763,69767,69779,69809,69827,69829,69833,69847,69857,69859,69877]
def s00017 : List ℕ := [69899,69929,69959,69997,70003,70009,70019,70039,70067,70079,70099,70117,70123,70139]
def s00018 : List ℕ := [70157,70163,70183,70199,70207,70223,70229,70237,70249,70289,70297,70309,70327,70373,70379,70393]
def s00019 : List ℕ := [70423,70429,70439,70457,70459,70487,70489,70507,70529,70537,70549,70573,70583,70589,70607,70627,70639]
def s00020 : List ℕ := [70657,70663,70667,70709,70717,70729,70753,70769,70783,70793,70843,70849,70853,70867,70877,70879]
def s00021 : List ℕ := [70913,70919,70937,70949,70957,70969,70979,70997,70999,71023,71039,71059,71069,71089,71119,71143,71147,71153,71167]
def s00022 : List ℕ := [71209,71233,71237,71249,71257,71263,71287,71293,71317,71327,71329,71339,71347,71353,71359,71363,71387,71389,71399,71413,71419]
def s00023 : List ℕ := [71429,71437,71443,71453,71473,71479,71483,71527,71549,71563,71569,71593,71597,71633,71647,71663]
def s00024 : List ℕ := [71693,71699,71713,71719,71777,71789,71807,71837,71849,71867,71879,71887,71899,71909,71917,71933]
def s00025 : List ℕ := [71947,71963,71983,71987,71993,71999,72019,72043,72053,72073,72077,72089,72103,72109,72139,72167,72169,72173]
def s00026 : List ℕ := [72223,72227,72229,72253,72269,72277,72287,72307,72313,72337,72367,72379,72383]
def s00027 : List ℕ := [72467,72469,72493,72497,72503,72533,72547,72559,72577,72613,72617,72623,72643,72647,72649,72673,72679,72689]
def s00028 : List ℕ := [72707,72719,72733,72739,72763,72767,72797,72817,72823,72859,72869,72883,72889,72893,72907,72923,72937,72949,72953,72959]
def s00029 : List ℕ := [72973,72977,72997,73009,73013,73019,73037,73039,73043,73063,73079,73127,73133,73189]
def s00030 : List ℕ := [73243,73259,73277,73303,73309,73327,73363,73369,73379,73387,73417,73433,73453,73459]
def s00031 : List ℕ := [73477,73483,73517,73523,73529,73547,73553,73583,73589,73597,73607,73609,73613,73637,73643,73673,73693,73699,73709,73727]
def s00032 : List ℕ := [73757,73783,73819,73823,73847,73859,73867,73877,73897,73907,73939,73943,73973]
def s00033 : List ℕ := [73999,74027,74047,74077,74093,74099,74143,74149,74159,74167,74177,74197,74203,74209,74219]
def s00034 : List ℕ := [74279,74287,74293,74297,74317,74323,74353,74357,74363,74377,74383,74413,74419,74449,74453,74489]
def s00035 : List ℕ := [74507,74509,74527,74567,74573,74587,74609,74623,74653,74687,74707,74713,74717,74719,74729,74747]
def s00036 : List ℕ := [74759,74779,74797,74827,74843,74857,74873,74887,74897,74923,74929,74933,74959]
def s00037 : List ℕ := [75013,75017,75029,75037,75079,75083,75109,75133,75149,75167,75169,75193,75217,75223,75227,75239,75253]
def s00038 : List ℕ := [75269,75289,75307,75323,75329,75337,75347,75353,75367,75377,75389,75403,75407,75437,75479,75503]
def s00039 : List ℕ := [75527,75533,75539,75553,75557,75577,75619,75629,75653,75659,75679,75683,75689,75703,75707,75709,75743,75767,75773]
def s00040 : List ℕ := [75793,75797,75833,75853,75869,75883,75913,75937,75967,75979,75983,75989,75997,76003]
def s00041 : List ℕ := [76039,76079,76099,76103,76123,76129,76147,76157,76159,76163,76207,76213,76243,76249,76253,76259,76283]
def s00042 : List ℕ := [76289,76303,76333,76343,76367,76369,76379,76387,76403,76423,76463,76487,76493,76507,76519,76537,76543]
def s00043 : List ℕ := [76579,76597,76607,76649,76667,76673,76679,76697,76717,76733,76753,76757,76777]
def s00044 : List ℕ := [76819,76829,76837,76847,76873,76883,76907,76913,76919,76949,76963,77003,77017,77023,77029,77047]
def s00045 : List ℕ := [77069,77093,77137,77153,77167,77213,77237,77239,77243,77263,77267,77269,77279]
def s00046 : List ℕ := [77323,77339,77347,77359,77369,77377,77383,77417,77447,77477,77479,77489,77509,77513,77527,77543,77549,77557,77563]
def s00047 : List ℕ := [77569,77573,77587,77617,77647,77659,77687,77689,77699,77713,77719,77723,77743,77747,77773,77783,77797,77813]
def s00048 : List ℕ := [77839,77849,77863,77867,77893,77899,77933,77969,77977,77983,77999,78007,78017,78049,78059,78079]
def s00049 : List ℕ := [78137,78139,78157,78163,78173,78179,78193,78203,78229,78233,78259,78277,78283,78307,78317]
def s00050 : List ℕ := [78347,78367,78427,78437,78467,78479,78487,78497,78509,78517,78539,78553,78569,78577,78583]
def s00051 : List ℕ := [78593,78607,78623,78649,78653,78697,78707,78713,78737,78787,78797,78803,78809,78823,78839]
def s00052 : List ℕ := [78853,78857,78877,78887,78889,78893,78919,78929,78977,78979,78989,79039,79043,79063,79087,79103]
def s00053 : List ℕ := [79133,79139,79147,79159,79193,79229,79259,79273,79279,79283,79309,79319,79333,79337,79349]
def s00054 : List ℕ := [79367,79379,79393,79397,79399,79423,79427,79433,79537,79549,79559,79579,79589,79609,79613]
def s00055 : List ℕ := [79627,79633,79657,79669,79687,79693,79699,79757,79769,79777,79813,79817,79823,79829,79843,79847]
def s00056 : List ℕ := [79873,79889,79903,79907,79939,79943,79967,79973,79979,79987,79997,79999,80039,80077,80107]
def s00057 : List ℕ := [80147,80149,80153,80167,80177,80209,80233,80239,80263,80273,80279,80287,80317,80329,80347,80363,80369]
def s00058 : List ℕ := [80387,80407,80429,80447,80449,80473,80489,80527,80537,80557,80567,80599,80603,80627,80629]
def s00059 : List ℕ := [80657,80669,80677,80687,80713,80737,80747,80749,80777,80779,80783,80789,80803,80809,80833,80849,80863]
def s00060 : List ℕ := [80897,80909,80917,80923,80929,80933,80953,80963,81013,81017,81019,81043,81047,81049,81077,81083,81097,81119]
def s00061 : List ℕ := [81157,81163,81173,81197,81199,81203,81223,81233,81239,81283,81293,81299,81307,81343,81349,81353,81359,81373]
def s00062 : List ℕ := [81409,81439,81457,81463,81509,81517,81527,81547,81553,81559,81563,81569,81619,81629,81637,81647,81649]
def s00063 : List ℕ := [81667,81677,81689,81707,81749,81769,81773,81799,81817,81847,81853,81869,81883,81899,81919]
def s00064 : List ℕ := [81929,81937,81943,81953,81967,81973,82003,82007,82013,82037,82039,82067,82073,82129,82139,82153,82163]
def s00065 : List ℕ := [82183,82189,82193,82207,82217,82219,82223,82237,82267,82279,82307,82339,82373,82387,82393]
def s00066 : List ℕ := [82457,82463,82469,82483,82487,82493,82499,82507,82529,82549,82559,82567,82609,82613,82619,82633,82657]
def s00067 : List ℕ := [82699,82727,82729,82759,82763,82787,82793,82799,82813,82837,82847,82883,82889,82903,82913,82939]
def s00068 : List ℕ := [82963,82997,83003,83009,83023,83047,83059,83077,83089,83093,83117,83137,83177]
def s00069 : List ℕ := [83203,83207,83219,83227,83243,83257,83273,83299,83339,83357,83383,83389,83399,83407,83417,83423,83443,83449]
def s00070 : List ℕ := [83459,83477,83497,83537,83557,83563,83579,83597,83609,83617,83639,83653,83663,83689]
def s00071 : List ℕ := [83717,83719,83737,83773,83813,83833,83843,83857,83869,83873,83903,83933,83939]
def s00072 : List ℕ := [83969,83983,83987,84017,84047,84053,84059,84067,84089,84127,84137,84143,84163,84179,84199,84223]
def s00073 : List ℕ := [84229,84239,84247,84263,84299,84307,84313,84317,84319,84347,84349,84377,84407,84437,84443,84449,84463,84467]
def s00074 : List ℕ := [84499,84503,84509,84523,84533,84589,84629,84649,84653,84659,84673,84697,84713,84719]
def s00075 : List ℕ := [84737,84787,84793,84809,84827,84857,84859,84869,84913,84919,84947,84977,84979]
def s00076 : List ℕ := [85009,85027,85037,85049,85087,85093,85109,85133,85147,85159,85193,85199,85213,85223,85229,85237,85243,85247]
def s00077 : List ℕ := [85259,85297,85303,85313,85333,85363,85369,85427,85429,85439,85447,85453,85469,85487]
def s00078 : List ℕ := [85513,85517,85523,85549,85577,85597,85607,85619,85627,85639,85643,85667,85669,85703,85717,85733]
def s00079 : List ℕ := [85793,85819,85829,85837,85843,85847,85853,85889,85903,85909,85933,85999]
def s00080 : List ℕ := [86017,86027,86029,86069,86077,86083,86113,86117,86137,86143,86179,86183,86197,86209,86239,86243,86249,86257,86263,86269]
def s00081 : List ℕ := [86287,86297,86323,86357,86369,86389,86399,86413,86423,86453,86467,86477,86509]
def s00082 : List ℕ := [86533,86539,86573,86579,86587,86627,86629,86677,86689,86693,86719,86729,86743,86753,86767,86783]
def s00083 : List ℕ := [86813,86843,86857,86869,86923,86927,86929,86959,86969,86993,87013,87037]
def s00084 : List ℕ := [87049,87083,87103,87107,87119,87133,87149,87179,87187,87223,87253,87257,87277,87293]
def s00085 : List ℕ := [87299,87317,87323,87337,87359,87383,87403,87407,87427,87433,87443,87473,87509,87523,87539,87547]
def s00086 : List ℕ := [87553,87557,87559,87583,87587,87589,87613,87623,87629,87643,87649,87679,87683,87697,87719,87739,87743,87767,87793,87797,87803]
def s00087 : List ℕ := [87833,87853,87869,87877,87887,87917,87943,87973,87977,88003,88007,88019,88037]
def s00088 : List ℕ := [88069,88079,88093,88117,88169,88177,88223,88237,88259,88289]
def s00089 : List ℕ := [88327,88337,88339,88379,88397,88423,88427,88463,88493,88499,88513,88523,88547]
def s00090 : List ℕ := [88589,88607,88609,88643,88657,88663,88667,88729,88747,88789,88793,88799,88807,88813,88817,88819]
def s00091 : List ℕ := [88853,88867,88873,88883,88897,88903,88919,88937,88969,88993,88997,89003,89009,89017,89057,89069,89083,89087]
def s00092 : List ℕ := [89107,89113,89119,89123,89137,89153,89189,89203,89209,89213,89227,89237,89269,89273,89293,89303,89317,89329]
def s00093 : List ℕ := [89363,89393,89399,89413,89417,89443,89449,89459,89477,89513,89519,89527,89533,89563,89567,89597,89599]
def s00094 : List ℕ := [89603,89627,89633,89653,89657,89669,89689,89753,89759,89767,89779,89783,89797,89809,89819,89833,89839,89849]
def s00095 : List ℕ := [89867,89899,89909,89917,89923,89939,89959,89963,89977,89983,89989,90007,90017,90019,90023,90053,90059,90073,90089,90107]
def s00096 : List ℕ := [90127,90149,90163,90173,90187,90197,90199,90217,90227,90239,90247,90263,90289,90313,90353,90359]
def s00097 : List ℕ := [90379,90397,90403,90437,90439,90469,90473,90499,90523,90527,90529,90533,90547,90583,90599,90617,90619]
def s00098 : List ℕ := [90647,90659,90677,90697,90703,90709,90749,90787,90793,90803,90823,90833,90847,90863]
def s00099 : List ℕ := [90887,90907,90947,90977,90989,90997,91009,91033,91079,91097,91099,91127,91129]
def s00100 : List ℕ := [91139,91153,91159,91163,91183,91193,91199,91229,91237,91243,91249,91253,91283,91297,91303,91309,91367,91369,91373,91387]
def s00101 : List ℕ := [91397,91423,91433,91453,91457,91459,91463,91499,91513,91573,91577,91583,91639]
def s00102 : List ℕ := [91673,91703,91753,91757,91807,91813,91823,91837,91867,91873]
def s00103 : List ℕ := [91909,91939,91943,91957,91967,91969,91997,92003,92009,92033,92077,92083,92119,92143,92153]
def s00104 : List ℕ := [92173,92177,92179,92189,92203,92219,92227,92233,92237,92269,92297,92317,92333,92347,92353,92357,92363,92369,92377,92383,92387,92399]
def s00105 : List ℕ := [92419,92459,92467,92479,92489,92503,92507,92557,92567,92569,92593,92623,92627,92639,92647,92657,92669]
def s00106 : List ℕ := [92683,92693,92699,92707,92717,92723,92737,92767,92779,92789,92809,92849,92857,92863,92867,92893,92899,92927]
def s00107 : List ℕ := [92959,92987,92993,93047,93053,93077,93083,93089,93097,93103,93113,93133,93139,93169,93179]
def s00108 : List ℕ := [93187,93199,93239,93253,93257,93283,93287,93307,93319,93323,93329,93337,93377,93383,93407,93419,93427]
def s00109 : List ℕ := [93463,93479,93487,93493,93497,93503,93523,93529,93553,93557,93559,93563,93607,93629,93683]
def s00110 : List ℕ := [93703,93719,93763,93787,93809,93827,93887,93889,93893,93913,93923,93937,93949]
def s00111 : List ℕ := [93967,93979,93983,93997,94007,94009,94033,94049,94057,94099,94109,94117,94153,94169,94207]
def s00112 : List ℕ := [94219,94229,94253,94273,94307,94309,94327,94343,94349,94379,94397,94399,94427,94433,94439,94447,94463]
def s00113 : List ℕ := [94477,94483,94513,94529,94543,94547,94559,94573,94583,94597,94603,94613,94649,94687,94693,94709]
def s00114 : List ℕ := [94723,94727,94747,94777,94789,94819,94823,94837,94847,94849,94873,94889,94903,94907,94933,94949]
def s00115 : List ℕ := [94993,94999,95003,95009,95027,95063,95083,95087,95089,95093,95107,95143,95153,95177,95189,95203,95213,95219]
def s00116 : List ℕ := [95233,95239,95257,95267,95273,95279,95287,95317,95327,95339,95369,95383,95393,95413,95419,95429,95443,95467,95479,95483]
def s00117 : List ℕ := [95527,95539,95549,95569,95597,95603,95617,95629,95633,95707,95713,95717,95723,95737]
def s00118 : List ℕ := [95747,95773,95783,95789,95803,95819,95857,95869,95873,95917,95923,95929,95947,95957,95959,95987,95989]
def s00119 : List ℕ := [96013,96043,96053,96059,96079,96097,96137,96149,96157,96167,96179,96199,96223,96233]
def s00120 : List ℕ := [96259,96263,96269,96293,96329,96337,96353,96377,96419,96443,96457,96469,96479,96487,96497]
def s00121 : List ℕ := [96517,96553,96557,96587,96589,96643,96667,96703,96737,96739,96749,96757,96763]
def s00122 : List ℕ := [96769,96779,96787,96797,96823,96827,96847,96857,96893,96907,96953,96959,96973,96979,96989,96997,97007]
def s00123 : List ℕ := [97039,97073,97103,97117,97127,97157,97159,97169,97177,97187,97213,97259]
def s00124 : List ℕ := [97283,97303,97327,97367,97369,97373,97379,97387,97397,97423,97429,97453,97459,97463,97499,97523]
def s00125 : List ℕ := [97549,97553,97577,97579,97583,97607,97609,97613,97673,97687,97729,97777,97787,97789]
def s00126 : List ℕ := [97813,97829,97843,97847,97849,97859,97879,97883,97919,97927,97943,97967,97973,97987,98009,98017,98047]
def s00127 : List ℕ := [98123,98129,98143,98179,98207,98213,98257,98269,98297,98299]
def s00128 : List ℕ := [98317,98323,98327,98347,98369,98377,98387,98389,98407,98419,98429,98443,98453,98459,98467,98473,98479,98507,98519,98543]
def s00129 : List ℕ := [98563,98573,98597,98627,98639,98663,98713,98717,98729,98773,98779,98807,98809]
def s00130 : List ℕ := [98837,98849,98867,98869,98887,98893,98897,98899,98909,98927,98929,98939,98947,98953,98963,98993,98999,99013,99017,99023,99053]
def s00131 : List ℕ := [99079,99083,99089,99103,99109,99119,99133,99137,99139,99149,99173,99223,99233,99257,99259,99277,99289,99317]
def s00132 : List ℕ := [99347,99367,99377,99397,99409,99439,99469,99487,99497,99523,99527,99529,99559,99563,99577]
def s00133 : List ℕ := [99607,99623,99643,99667,99679,99707,99709,99713,99719,99733,99767,99787,99793,99809,99817,99823,99829,99833,99839]
def s00134 : List ℕ := [99877,99907,99923,99929,99989,100003,100019,100043,100049,100057,100069]
def s00135 : List ℕ := [100103,100109,100129,100153,100169,100183,100189,100193,100207,100213,100237,100279,100297,100313,100333,100343]
def s00136 : List ℕ := [100357,100363,100379,100393,100417,100447,100459,100469,100483,100493,100517,100519,100523,100537,100547,100549,100559]
def s00137 : List ℕ := [100609,100613,100649,100669,100673,100693,100699,100703,100733,100747,100769,100787,100799,100823,100829,100847,100853]
def s00138 : List ℕ := [100907,100927,100937,100943,100957,100987,100999,101009,101027,101063,101089,101107,101113,101119]
def s00139 : List ℕ := [101149,101159,101173,101183,101197,101203,101207,101209,101267,101273,101279,101293,101323,101333,101347,101359,101363]
def s00140 : List ℕ := [101377,101383,101399,101419,101429,101449,101467,101477,101483,101489,101503,101513,101527,101533,101537,101573,101599,101603]
def s00141 : List ℕ := [101653,101663,101693,101719,101723,101737,101747,101749,101789,101807,101833,101837,101839,101863,101869,101873,101879]
def s00142 : List ℕ := [101917,101929,101939,101957,101963,101977,101987,101999,102013,102019,102023,102043,102059,102077,102079,102107,102139]
def s00143 : List ℕ := [102149,102197,102199,102203,102217,102229,102233,102253,102259,102293,102299,102317,102329,102337,102359,102367,102397]
def s00144 : List ℕ := [102407,102433,102437,102497,102499,102503,102523,102533,102539,102547,102559,102563,102587,102593,102607,102643,102653]
def s00145 : List ℕ := [102667,102673,102677,102679,102763,102769,102793,102797,102829,102859,102877]
def s00146 : List ℕ := [102913,102929,102967,102983,103007,103043,103049,103067,103069,103079,103087,103093,103099]
def s00147 : List ℕ := [103177,103183,103217,103237,103289,103307,103319,103333,103349,103357,103387,103393,103399,103409,103423]
def s00148 : List ℕ := [103457,103483,103529,103549,103553,103567,103573,103577,103583,103613,103619,103643,103657,103669]
def s00149 : List ℕ := [103687,103699,103703,103723,103787,103813,103843,103867,103889,103903,103913,103919]
def s00150 : List ℕ := [103963,103967,103969,103979,103993,103997,104003,104009,104033,104047,104053,104059,104087,104089,104107,104113,104119,104123,104147,104149,104173,104179,104183]
def s00151 : List ℕ := [104207,104233,104239,104243,104287,104297,104309,104323,104327,104369,104383,104393,104399,104417]
def s00152 : List ℕ := [104459,104473,104479,104513,104527,104537,104543,104549,104579,104593,104597,104623,104639,104659,104677,104683,104693]
def s00153 : List ℕ := [104707,104717,104723,104729,104743,104759,104773,104779,104803,104827,104849,104869,104879,104917,104933,104947,104953]
def s00154 : List ℕ := [104987,104999,105019,105023,105037,105097,105107,105137,105143,105167,105173,105199]
def s00155 : List ℕ := [105227,105229,105239,105253,105263,105269,105277,105319,105323,105337,105359,105373,105379,105389,105397,105407,105437,105449,105467]
def s00156 : List ℕ := [105499,105509,105517,105527,105529,105533,105557,105563,105607,105613,105619,105649,105653,105667,105683,105727]
def s00157 : List ℕ := [105733,105767,105769,105817,105829,105863,105883,105899,105907,105913,105929,105943,105953,105967,105977,105983]
def s00158 : List ℕ := [105997,106019,106033,106087,106103,106109,106123,106129,106163,106187,106189,106207,106213,106219]
def s00159 : List ℕ := [106243,106273,106277,106279,106297,106303,106307,106349,106357,106363,106367,106373,106397,106417,106427,106433,106453,106487]
def s00160 : List ℕ := [106537,106543,106619,106627,106637,106649,106657,106663,106669,106699,106703,106739,106747]
def s00161 : List ℕ := [106753,106759,106783,106787,106823,106853,106859,106867,106877,106903,106907,106937,106949,106957,106963,106979,106993]
def s00162 : List ℕ := [107053,107057,107069,107077,107089,107099,107119,107123,107137,107183,107197,107209,107227,107243]
def s00163 : List ℕ := [107269,107273,107279,107309,107323,107347,107357,107377,107449,107453,107467,107473,107507]
def s00164 : List ℕ := [107563,107599,107603,107609,107647,107687,107693,107699,107717,107719,107773]
def s00165 : List ℕ := [107777,107827,107837,107839,107843,107857,107867,107873,107897,107903,107923,107927,107999,108007,108013,108023]
def s00166 : List ℕ := [108037,108079,108089,108107,108109,108127,108139,108179,108187,108193,108203,108217,108233,108247,108263,108287]
def s00167 : List ℕ := [108289,108293,108343,108347,108377,108379,108413,108439,108457,108463,108497,108499,108503,108517,108533]
def s00168 : List ℕ := [108553,108557,108587,108637,108643,108649,108677,108707,108709,108727,108739,108769,108793,108799]
def s00169 : List ℕ := [108803,108827,108863,108877,108883,108887,108893,108907,108917,108923,108929,108943,108947,108949,108959,108967,109013,109037,109049]
def s00170 : List ℕ := [109063,109097,109103,109133,109139,109147,109159,109169,109199,109229,109253,109267,109279,109297,109303]
def s00171 : List ℕ := [109313,109357,109363,109367,109387,109397,109423,109433,109453,109469,109507,109517,109519,109537,109547,109567]
def s00172 : List ℕ := [109579,109589,109597,109609,109619,109639,109663,109673,109717,109789,109793,109807,109819]
def s00173 : List ℕ := [109829,109843,109847,109849,109859,109873,109883,109897,109903,109913,109919,109937,109943,109987,110017,110023,110039,110063,110069]
def s00174 : List ℕ := [110083,110119,110129,110183,110233,110237,110269,110273,110323]
def s00175 : List ℕ := [110339,110359,110419,110437,110459,110477,110479,110503,110527,110533,110543,110557,110563,110567,110573,110587]
def s00176 : List ℕ := [110597,110609,110623,110629,110647,110729,110749,110753,110777,110813,110819]
def s00177 : List ℕ := [110849,110863,110879,110899,110917,110923,110927,110933,110939,110947,110969,110989,111029,111043,111049,111053,111103]
def s00178 : List ℕ := [111109,111119,111127,111143,111149,111187,111217,111227,111229,111253,111263,111269,111323,111337,111347]
def s00179 : List ℕ := [111373,111409,111427,111439,111443,111467,111493,111497,111509,111533,111577,111593,111599]
def s00180 : List ℕ := [111637,111653,111659,111667,111697,111733,111767,111773,111779,111799,111829,111833,111847,111857,111863,111869]
def s00181 : List ℕ := [111893,111913,111919,111949,111953,111959,111973,111977,112019,112067,112069,112087,112097,112103]
def s00182 : List ℕ := [112129,112139,112153,112163,112199,112207,112213,112223,112237,112247,112249,112253,112279,112289,112297,112327,112339,112349,112363]
def s00183 : List ℕ := [112397,112403,112429,112459,112543,112559,112573,112577,112583,112589,112603]
def s00184 : List ℕ := [112657,112663,112687,112757,112759,112787,112799,112807,112843,112859,112877]
def s00185 : List ℕ := [112909,112913,112919,112927,112939,112967,112979,112997,113023,113027,113039,113063,113083,113089,113093,113117,113123,113143,113147,113149]
def s00186 : List ℕ := [113159,113167,113173,113177,113189,113209,113213,113227,113233,113279,113287,113327,113329,113359,113363,113383]
def s00187 : List ℕ := [113417,113437,113453,113467,113489,113497,113513,113537,113539,113557,113567,113623,113647,113657]
def s00188 : List ℕ := [113683,113717,113719,113723,113749,113759,113777,113779,113783,113797,113809,113819,113837,113843,113899,113903,113909]
def s00189 : List ℕ := [113933,113947,113957,113963,113983,113989,114013,114043,114067,114073,114077,114083,114089,114113,114143,114157,114167]
def s00190 : List ℕ := [114193,114197,114199,114203,114217,114229,114259,114269,114277,114299,114319,114329,114407,114419]
def s00191 : List ℕ := [114467,114473,114487,114493,114553,114577,114593,114599,114613,114617,114643,114659,114679]
def s00192 : List ℕ := [114689,114713,114743,114749,114757,114769,114773,114797,114799,114809,114827,114833,114847,114859,114883,114889,114913]
def s00193 : List ℕ := [114967,114973,114997,115013,115019,115067,115079,115099,115117,115123,115127,115133,115153,115163,115183]
def s00194 : List ℕ := [115223,115237,115249,115259,115279,115303,115309,115319,115327,115337,115343,115399,115429]
def s00195 : List ℕ := [115459,115469,115513,115523,115547,115553,115589,115597,115603,115613,115637,115657,115663,115679,115693]
def s00196 : List ℕ := [115727,115733,115757,115763,115769,115777,115783,115793,115807,115823,115837,115849,115853,115859,115877,115879,115883,115903,115933,115963]
def s00197 : List ℕ := [115979,115987,116027,116047,116089,116099,116107,116113,116159,116167,116177,116189]
def s00198 : List ℕ := [116239,116243,116257,116269,116273,116279,116293,116329,116359,116387,116423,116437,116443,116447]
def s00199 : List ℕ := [116483,116507,116533,116537,116539,116549,116579,116593,116639,116657,116663,116687,116707,116719]
def s00200 : List ℕ := [116747,116789,116797,116803,116819,116827,116833,116849,116867,116903,116923,116929,116933,116953,116959,116969,116989]
def s00201 : List ℕ := [116993,117017,117023,117037,117043,117053,117109,117119,117127,117133,117163,117167,117203,117209,117223,117239]
def s00202 : List ℕ := [117259,117269,117307,117319,117329,117353,117373,117389,117413,117427,117443,117497,117499,117503]
def s00203 : List ℕ := [117517,117529,117563,117577,117617,117619,117643,117659,117673,117679,117703,117727,117757]
def s00204 : List ℕ := [117763,117773,117779,117787,117797,117809,117833,117839,117877,117883,117889,117899,117917,117937,117959,117973,117977,117979,117989]
def s00205 : List ℕ := [118033,118037,118043,118057,118093,118127,118147,118163,118169,118189,118213,118247,118249,118259]
def s00206 : List ℕ := [118273,118277,118297,118343,118369,118373,118387,118399,118409,118429,118453,118463,118493]
def s00207 : List ℕ := [118529,118543,118549,118583,118589,118603,118619,118633,118669,118673,118687,118709,118717,118739,118747,118757]
def s00208 : List ℕ := [118787,118799,118819,118843,118873,118897,118903,118907,118913,118927,118973,119027,119033,119039]
def s00209 : List ℕ := [119047,119057,119083,119087,119089,119099,119107,119129,119159,119173,119179,119183,119227,119233,119237,119243,119267,119293]
def s00210 : List ℕ := [119297,119299,119359,119363,119389,119417,119419,119429,119447,119489,119503,119513,119533,119549]
def s00211 : List ℕ := [119557,119563,119569,119617,119627,119633,119653,119657,119659,119677,119687,119689,119699,119723,119737,119747,119759,119773,119797]
def s00212 : List ℕ := [119809,119813,119827,119839,119849,119869,119923,119929,119963,119983,119993,120017,120047,120049]
def s00213 : List ℕ := [120067,120077,120079,120097,120103,120163,120167,120193,120199,120209,120223,120233,120247,120283,120299,120319]
def s00214 : List ℕ := [120349,120383,120397,120413,120427,120473,120503,120539,120557,120563,120569]
def s00215 : List ℕ := [120577,120587,120607,120619,120623,120647,120677,120689,120709,120713,120737,120739,120749,120763,120767,120779,120817,120823,120829]
def s00216 : List ℕ := [120833,120847,120863,120877,120889,120899,120907,120917,120919,120929,120937,120943,120947,120977,120997,121013,121019,121039,121063,121067]
def s00217 : List ℕ := [121123,121139,121157,121169,121189,121229,121259,121267,121283,121309,121327,121333,121343]
def s00218 : List ℕ := [121349,121357,121367,121369,121379,121403,121439,121447,121453,121469,121487,121493,121507,121523,121547,121553,121559,121577,121579]
def s00219 : List ℕ := [121607,121609,121633,121637,121697,121727,121763,121787,121843,121853]
def s00220 : List ℕ := [121867,121883,121889,121909,121937,121949,121963,121967,121997,122029,122033,122039,122053,122069,122099]
def s00221 : List ℕ := [122117,122147,122149,122167,122173,122203,122207,122209,122219,122263,122267,122273,122279,122323,122327,122347,122363]
def s00222 : List ℕ := [122387,122389,122393,122399,122443,122449,122453,122477,122489,122497,122509,122527,122533,122557,122579,122597,122599,122609]
def s00223 : List ℕ := [122653,122663,122693,122719,122743,122753,122777,122789,122819,122827,122833,122839,122849,122867,122869]
def s00224 : List ℕ := [122887,122929,122939,122953,122957,122963,123007,123017,123049,123059,123077,123083,123113,123127]
def s00225 : List ℕ := [123143,123169,123203,123209,123229,123239,123259,123269,123289,123307,123323,123373,123377,123379]
def s00226 : List ℕ := [123397,123407,123419,123427,123433,123439,123449,123457,123479,123493,123499,123503,123517,123527,123547,123553,123583,123593,123619,123637]
def s00227 : List ℕ := [123653,123667,123677,123707,123719,123733,123737,123757,123787,123803,123817,123833,123853,123887]
def s00228 : List ℕ := [123923,123953,123973,123979,123983,123989,123997,124087,124097,124123,124133,124139,124147,124153]
def s00229 : List ℕ := [124183,124193,124199,124213,124247,124249,124277,124297,124303,124309,124337,124343,124349,124363,124367]
def s00230 : List ℕ := [124427,124429,124433,124447,124459,124477,124489,124493,124513,124529,124567,124633,124643,124669]
def s00231 : List ℕ := [124673,124693,124699,124703,124717,124739,124753,124759,124769,124777,124783,124793,124799,124819,124823,124847,124853,124897,124907,124909,124919]
def s00232 : List ℕ := [124979,124987,125003,125017,125029,125063,125093,125107,125113,125117,125119,125149,125183]
def s00233 : List ℕ := [125197,125207,125219,125243,125269,125287,125299,125303,125329,125339,125353,125383,125387,125399,125407,125423,125429]
def s00234 : List ℕ := [125453,125497,125507,125509,125527,125539,125617,125627,125639,125659,125669,125683,125687,125693]
def s00235 : List ℕ := [125707,125717,125737,125743,125753,125777,125789,125803,125813,125863,125887,125897,125899,125927,125929,125933]
def s00236 : List ℕ := [125959,125963,126013,126019,126023,126037,126047,126067,126079,126097,126127,126143,126173,126199]
def s00237 : List ℕ := [126223,126227,126229,126233,126257,126307,126317,126323,126337,126349,126359,126397,126433,126443,126457]
def s00238 : List ℕ := [126473,126487,126493,126499,126517,126547,126613,126653,126683,126703,126713]
def s00239 : List ℕ := [126733,126739,126743,126757,126823,126827,126839,126857,126859,126913,126943,126949,126967]
def s00240 : List ℕ := [126989,127033,127037,127079,127103,127123,127133,127139,127157,127163,127189,127207,127217,127219]
def s00241 : List ℕ := [127247,127249,127277,127289,127343,127363,127373,127403,127423,127447,127453,127487]
def s00242 : List ℕ := [127493,127507,127529,127549,127579,127583,127597,127607,127609,127643,127649,127657,127663,127669,127679,127703,127709,127717,127727,127733]
def s00243 : List ℕ := [127747,127763,127817,127819,127837,127843,127849,127859,127867,127873,127877,127913,127973,127979,127997]
def s00244 : List ℕ := [128033,128047,128053,128099,128119,128153,128159,128173,128189,128203,128213,128237,128239]
def s00245 : List ℕ := [128257,128273,128287,128327,128339,128347,128377,128389,128393,128399,128413,128437,128449,128467,128473,128477,128483,128489,128509]
def s00246 : List ℕ := [128519,128549,128563,128599,128603,128629,128659,128663,128669,128677,128683,128693,128717,128747,128749,128767]
def s00247 : List ℕ := [128813,128819,128833,128837,128857,128873,128879,128903,128923,128939,128959,128969,128983,128987,128993,129023]
def s00248 : List ℕ := [129037,129049,129083,129089,129097,129113,129119,129127,129169,129187,129193,129197,129209,129223,129229,129263,129277]
def s00249 : List ℕ := [129287,129289,129293,129313,129347,129379,129403,129419,129443,129449,129457,129469,129497,129499,129509,129517,129527,129533]
def s00250 : List ℕ := [129539,129553,129587,129589,129593,129607,129629,129707,129719,129733,129737,129749,129757,129763,129769]
def s00251 : List ℕ := [129793,129803,129853,129887,129893,129917,129919,129937,129953,129959,129967,130003,130027]
def s00252 : List ℕ := [130057,130069,130073,130079,130087,130099,130127,130147,130183,130199,130223,130253,130259,130267,130279,130303]
def s00253 : List ℕ := [130307,130337,130343,130349,130363,130367,130369,130379,130399,130409,130423,130439,130447,130457,130469,130477,130483,130489,130513,130517,130523,130547,130553]
def s00254 : List ℕ := [130579,130589,130619,130633,130639,130643,130649,130657,130687,130693,130699,130729,130769,130783,130787,130807]
def s00255 : List ℕ := [130817,130829,130843,130859,130873,130927,130957,130973,130987,131009,131023,131059,131063]
def s00256 : List ℕ := [131113,131129,131143,131149,131203,131213,131249,131267,131293,131297,131303,131317]
def s00257 : List ℕ := [131357,131363,131413,131437,131447,131449,131477,131489,131497,131507,131519,131543]
def s00258 : List ℕ := [131617,131627,131639,131687,131707,131713,131743,131749,131759,131777,131779,131783,131797,131837,131839]
def s00259 : List ℕ := [131849,131893,131899,131909,131927,131933,131939,131947,131959,131969,132019,132047,132049,132059]
def s00260 : List ℕ := [132103,132109,132113,132137,132157,132169,132173,132199,132229,132233,132247,132257,132263,132283,132287,132299,132313,132347]
def s00261 : List ℕ := [132367,132383,132403,132409,132437,132439,132469,132523,132527,132529,132547,132589,132607]
def s00262 : List ℕ := [132619,132623,132637,132647,132667,132679,132689,132697,132707,132709,132739,132749,132757,132763,132817,132833,132857,132859,132863]
def s00263 : List ℕ := [132887,132893,132929,132947,132949,132953,132967,132989,133013,133033,133039,133069,133073,133087,133097,133103,133109,133117]
def s00264 : List ℕ := [133153,133157,133169,133183,133187,133253,133277,133279,133283,133303,133319,133327,133337]
def s00265 : List ℕ := [133379,133387,133403,133439,133447,133493,133499,133543,133559,133583,133597]
def s00266 : List ℕ := [133633,133649,133657,133669,133673,133697,133709,133717,133733,133769,133813,133843,133853,133873,133877]
def s00267 : List ℕ := [133919,133949,133963,133967,133979,133993,133999,134033,134039,134047,134053,134059,134077,134087,134089,134093,134129]
def s00268 : List ℕ := [134153,134177,134207,134213,134219,134227,134243,134257,134263,134269,134287,134293,134327,134333,134339,134353,134359,134363,134399]
def s00269 : List ℕ := [134417,134443,134489,134503,134507,134513,134587,134593,134597,134609,134639]
def s00270 : List ℕ := [134677,134683,134699,134707,134753,134789,134807,134837,134839,134857,134867,134873,134887,134909]
def s00271 : List ℕ := [134917,134923,134989,134999,135007,135017,135019,135029,135043,135059,135077,135089,135119]
def s00272 : List ℕ := [135173,135193,135197,135209,135257,135277,135283,135319,135329,135347,135349,135353,135367,135403,135409]
def s00273 : List ℕ := [135427,135433,135449,135463,135467,135469,135479,135497,135533,135589,135599,135607,135613,135617,135623,135637,135647,135649]
def s00274 : List ℕ := [135719,135727,135743,135757,135787,135799,135829,135859,135887,135893,135913,135929]
def s00275 : List ℕ := [135937,135977,135979,136013,136027,136033,136043,136057,136067,136093,136099,136133,136139,136163,136177,136189]
def s00276 : List ℕ := [136193,136207,136217,136223,136237,136247,136277,136303,136309,136319,136327,136333,136337,136343,136373,136379,136393,136397,136399,136403,136417,136429,136447]
def s00277 : List ℕ := [136453,136463,136483,136519,136523,136537,136547,136559,136573,136603,136607,136649,136657,136693]
def s00278 : List ℕ := [136709,136727,136733,136739,136753,136769,136777,136813,136849,136859,136879,136883,136889,136897,136943,136949]
def s00279 : List ℕ := [136963,136973,136979,136993,136999,137029,137077,137087,137117,137119,137143,137147,137153,137177,137183,137197,137209]
def s00280 : List ℕ := [137219,137273,137279,137303,137339,137353,137359,137363,137369,137383,137387,137393,137399,137413,137437,137443,137447,137453]
def s00281 : List ℕ := [137477,137483,137507,137519,137537,137567,137573,137587,137593,137597,137623,137639,137653,137659,137699,137707,137713,137723]
def s00282 : List ℕ := [137737,137743,137777,137827,137849,137867,137869,137873,137909,137927,137933,137947,137957,137983]
def s00283 : List ℕ := [137993,137999,138053,138059,138077,138079,138107,138113,138139,138157,138163,138179,138197,138209,138239]
def s00284 : List ℕ := [138247,138283,138289,138319,138323,138337,138349,138373,138389,138403,138407,138427,138433,138469,138493]
def s00285 : List ℕ := [138497,138547,138559,138563,138569,138577,138587,138599,138617,138629,138637,138647,138679,138683,138727,138739]
def s00286 : List ℕ := [138763,138793,138797,138799,138829,138863,138869,138883,138889,138893,138899,138917,138923,138937,138967,138977]
def s00287 : List ℕ := [139033,139067,139079,139109,139123,139133,139169,139177,139187,139199]
def s00288 : List ℕ := [139267,139273,139297,139303,139309,139313,139339,139343,139369,139387,139393,139397,139409,139423,139429,139439,139457,139459,139483,139487,139493]
def s00289 : List ℕ := [139547,139589,139597,139609,139619,139627,139663,139697,139703,139709,139729,139739,139747,139753,139759]
def s00290 : List ℕ := [139787,139813,139837,139883,139907,139939,139943,139967,139969,139987,139999,140009]
def s00291 : List ℕ := [140053,140057,140069,140123,140143,140159,140167,140177,140197,140207,140227,140237,140249,140263,140269]
def s00292 : List ℕ := [140297,140317,140333,140339,140363,140407,140417,140419,140423,140443,140449,140453,140473,140477,140527,140533]
def s00293 : List ℕ := [140549,140587,140593,140603,140617,140627,140629,140639,140663,140677,140683,140689,140717,140729,140759,140773,140779,140797]
def s00294 : List ℕ := [140813,140827,140839,140867,140869,140893,140909,140929,140939,140977,140983,140989,141023]
def s00295 : List ℕ := [141073,141079,141107,141157,141179,141199,141209,141223,141233,141257,141263,141269,141277,141283,141307]
def s00296 : List ℕ := [141319,141353,141359,141397,141403,141413,141439,141443,141497,141499,141529,141539]
def s00297 : List ℕ := [141587,141613,141619,141623,141629,141637,141649,141653,141667,141677,141689,141697,141707,141709,141719,141767,141769,141773,141793,141803]
def s00298 : List ℕ := [141829,141833,141853,141863,141907,141937,141959,142007,142039,142049,142057,142067]
def s00299 : List ℕ := [142097,142099,142123,142157,142159,142169,142183,142193,142217,142237,142297,142319,142327]
def s00300 : List ℕ := [142357,142369,142403,142433,142453,142469,142537,142543,142547,142553,142559,142567,142573,142589]
def s00301 : List ℕ := [142607,142609,142619,142657,142673,142697,142757,142759,142787,142789,142799,142837]
def s00302 : List ℕ := [142867,142873,142897,142907,142939,142949,142963,142969,142973,142979,142993,143053,143063,143093]
def s00303 : List ℕ := [143113,143137,143159,143177,143197,143239,143249,143257,143263,143287,143329,143333,143357]
def s00304 : List ℕ := [143387,143419,143443,143467,143477,143483,143489,143503,143509,143513,143519,143527,143537,143567,143569,143573,143593,143609]
def s00305 : List ℕ := [143629,143653,143669,143677,143687,143699,143729,143743,143779,143797,143807,143813,143827,143833]
def s00306 : List ℕ := [143873,143879,143909,143947,143953,143977,143999,144013,144037,144073,144103]
def s00307 : List ℕ := [144139,144163,144167,144169,144173,144203,144223,144247,144253,144259,144289,144299,144307,144323,144349,144379,144383]
def s00308 : List ℕ := [144407,144409,144413,144427,144439,144479,144497,144539,144563,144577,144583,144589,144593,144629]
def s00309 : List ℕ := [144659,144667,144709,144719,144737,144757,144763,144779,144817,144829,144839,144847,144883,144887,144889]
def s00310 : List ℕ := [144899,144917,144967,144973,144983,145007,145009,145037,145043,145063,145069,145109,145133,145139]
def s00311 : List ℕ := [145177,145193,145207,145213,145219,145253,145259,145267,145289,145303,145307,145349,145399]
def s00312 : List ℕ := [145417,145423,145433,145459,145477,145513,145517,145543,145547,145549,145577,145603,145633,145637,145643]
def s00313 : List ℕ := [145679,145687,145703,145709,145723,145753,145757,145777,145799,145807,145819,145823,145829,145879,145897,145903]
def s00314 : List ℕ := [145933,145949,145967,145969,145987,146009,146023,146033,146057,146059,146063,146077,146093,146117,146173]
def s00315 : List ℕ := [146197,146203,146213,146239,146249,146273,146297,146299,146309,146317,146323,146347,146359,146369,146383,146389,146407,146417,146423]
def s00316 : List ℕ := [146437,146449,146477,146513,146519,146527,146539,146543,146563,146603,146617,146639,146647,146669,146683]
def s00317 : List ℕ := [146719,146743,146749,146767,146777,146807,146819,146833,146837,146843,146849,146857,146893,146917,146933]
def s00318 : List ℕ := [146953,146977,146987,146989,147029,147047,147073,147083,147089,147097,147107,147137,147139,147163,147179,147197]
def s00319 : List ℕ := [147209,147227,147229,147253,147263,147283,147293,147299,147319,147347,147353,147377,147397,147409,147419,147449]
def s00320 : List ℕ := [147457,147487,147503,147517,147547,147557,147583,147607,147613,147617,147647,147673,147689,147703,147709]
def s00321 : List ℕ := [147727,147739,147743,147769,147773,147779,147787,147793,147827,147853,147859,147863,147919,147937,147949]
def s00322 : List ℕ := [147977,147997,148013,148063,148073,148079,148123,148147,148153,148157,148193,148199]
def s00323 : List ℕ := [148229,148243,148249,148279,148303,148339,148367,148387,148399,148403,148429,148439,148457,148469]
def s00324 : List ℕ := [148483,148517,148537,148549,148573,148579,148609,148627,148633,148639,148663,148667,148669,148693,148723,148727]
def s00325 : List ℕ := [148747,148763,148783,148793,148817,148829,148859,148867,148873,148913,148927,148933,148949,148957]
def s00326 : List ℕ := [148997,149027,149033,149053,149059,149069,149077,149087,149099,149113,149119,149143,149153,149173,149183,149197,149213,149239]
def s00327 : List ℕ := [149249,149257,149269,149287,149297,149309,149323,149333,149377,149393,149399,149417,149419,149423,149459,149489,149497,149503]
def s00328 : List ℕ := [149519,149543,149563,149579,149603,149623,149627,149629,149689,149713,149717,149729,149749,149759]
def s00329 : List ℕ := [149767,149803,149827,149837,149867,149893,149899,149909,149939,149953,149969,149993]
def s00330 : List ℕ := [150053,150067,150083,150097,150107,150169,150193,150197,150203,150209,150217,150223,150239]
def s00331 : List ℕ := [150287,150299,150323,150329,150343,150373,150377,150379,150407,150413,150427,150439,150473,150497,150503,150517,150523]
def s00332 : List ℕ := [150533,150559,150583,150589,150607,150617,150649,150659,150697,150707,150743,150767,150769,150779]
def s00333 : List ℕ := [150797,150827,150833,150847,150869,150883,150889,150907,150919,150929,150959,150967,150979,150989,151007,151009,151013,151027]
def s00334 : List ℕ := [151049,151057,151153,151157,151163,151169,151189,151213,151237,151243,151247,151253,151273,151279,151289]
def s00335 : List ℕ := [151303,151337,151339,151343,151357,151379,151397,151423,151429,151433,151477,151483,151499,151507,151517,151523,151537,151549]
def s00336 : List ℕ := [151553,151579,151597,151603,151609,151637,151643,151667,151673,151687,151693,151703,151717,151729,151733,151769,151783,151787,151799]
def s00337 : List ℕ := [151813,151817,151847,151849,151883,151897,151903,151909,151937,151939,151967,151969,152003,152017,152027,152029,152039,152063]
def s00338 : List ℕ := [152077,152093,152123,152147,152183,152189,152197,152203,152213,152239,152249,152267,152293,152297]
def s00339 : List ℕ := [152363,152377,152393,152407,152417,152419,152429,152443,152459,152519,152533,152539,152563,152567]
def s00340 : List ℕ := [152597,152599,152617,152623,152629,152639,152657,152717,152723,152753,152767,152777,152783,152809,152819]
def s00341 : List ℕ := [152833,152837,152839,152843,152857,152879,152897,152909,152939,152947,152953,152959,152989,152993,153059,153067,153073,153077]
def s00342 : List ℕ := [153089,153107,153113,153133,153247,153259,153269,153277,153287,153313,153319,153337,153343]
def s00343 : List ℕ := [153353,153359,153379,153407,153427,153437,153449,153457,153469,153487,153499,153509,153523,153529,153533,153557,153563,153589]
def s00344 : List ℕ := [153607,153623,153649,153689,153719,153733,153739,153743,153757,153763]
def s00345 : List ℕ := [153877,153887,153889,153913,153929,153947,153949,153997,154027,154043,154057,154067,154073,154079,154087,154097]
def s00346 : List ℕ := [154127,154153,154159,154183,154213,154229,154243,154247,154267,154277,154279,154303,154313,154333,154339]
def s00347 : List ℕ := [154369,154373,154387,154409,154417,154423,154439,154459,154487,154493,154523,154543,154573,154579,154589,154613,154619]
def s00348 : List ℕ := [154643,154669,154699,154723,154727,154733,154747,154753,154787,154789,154799,154807,154823,154849,154873,154877]
def s00349 : List ℕ := [154883,154897,154927,154933,154937,154943,155003,155009,155017,155027,155047,155069,155083,155087,155119]
def s00350 : List ℕ := [155137,155153,155167,155203,155209,155219,155269,155299,155303,155317,155327,155333,155377,155383,155387]
def s00351 : List ℕ := [155399,155413,155423,155443,155453,155473,155509,155537,155539,155557,155569,155579,155593,155599,155609,155627]
def s00352 : List ℕ := [155657,155663,155689,155693,155699,155707,155717,155719,155723,155747,155773,155777,155783,155797,155809,155833,155849,155863,155887,155893]
def s00353 : List ℕ := [156007,156019,156059,156089,156109,156119,156127,156139,156157]
def s00354 : List ℕ := [156217,156227,156229,156253,156259,156269,156307,156319,156329,156347,156353]
def s00355 : List ℕ := [156419,156437,156467,156487,156493,156539,156577,156589,156593,156619,156623,156659]
def s00356 : List ℕ := [156677,156679,156683,156703,156719,156727,156733,156749,156797,156799,156817,156823,156833,156887,156899,156913]
def s00357 : List ℕ := [156943,156967,157007,157019,157037,157049,157057,157103,157109,157127,157133,157163,157177]
def s00358 : List ℕ := [157189,157207,157219,157229,157243,157247,157253,157259,157273,157277,157279,157303,157307,157327,157349,157363,157393,157427,157429,157433]
def s00359 : List ℕ := [157457,157477,157483,157513,157519,157543,157559,157579,157627,157637,157639,157649,157667,157669,157679]
def s00360 : List ℕ := [157733,157739,157747,157769,157793,157813,157823,157837,157867,157877,157889,157907,157933]
def s00361 : List ℕ := [158003,158009,158017,158029,158047,158077,158113,158129,158143,158189]
def s00362 : List ℕ := [158209,158227,158233,158243,158269,158293,158303,158329,158357,158359,158363,158393,158419,158429,158443,158449]
def s00363 : List ℕ := [158489,158507,158519,158527,158537,158563,158567,158573,158597,158617,158633,158647,158657,158663,158699]
def s00364 : List ℕ := [158749,158759,158777,158803,158843,158863,158867,158909,158923,158927,158959]
def s00365 : List ℕ := [158993,159013,159017,159023,159059,159073,159079,159097,159113,159119,159157,159167,159169,159179,159193,159199,159209,159227]
def s00366 : List ℕ := [159233,159287,159293,159319,159337,159347,159349,159389,159403,159407,159437,159457,159463,159469,159473]
def s00367 : List ℕ := [159499,159503,159539,159553,159569,159589,159617,159623,159629,159667,159673,159683,159697,159707,159737,159739]
def s00368 : List ℕ := [159763,159769,159773,159779,159787,159793,159799,159833,159839,159853,159857,159899,159977,159979]
def s00369 : List ℕ := [160009,160019,160033,160049,160079,160087,160093,160117,160159,160163,160169,160183,160207,160217,160253]
def s00370 : List ℕ := [160309,160313,160319,160343,160357,160367,160373,160387,160397,160403,160409,160423,160453,160483,160499,160507]
def s00371 : List ℕ := [160553,160579,160603,160619,160627,160637,160639,160649,160663,160669,160687,160697,160709,160723,160739,160757]
def s00372 : List ℕ := [160789,160807,160813,160817,160829,160877,160879,160903,160907,160933,160967,160969,160997,161009,161017]
def s00373 : List ℕ := [161033,161039,161047,161053,161087,161123,161137,161149,161159,161167,161233,161237,161267]
def s00374 : List ℕ := [161303,161309,161323,161333,161339,161363,161377,161387,161407,161453,161459,161503,161507,161527]
def s00375 : List ℕ := [161543,161563,161573,161599,161627,161639,161659,161683,161717,161729,161743,161753,161779,161783]
def s00376 : List ℕ := [161839,161869,161873,161879,161923,161947,161957,161969,161983,161999,162007,162017]
def s00377 : List ℕ := [162053,162059,162109,162119,162143,162209,162229,162257,162263,162269,162277,162287,162289,162293]
def s00378 : List ℕ := [162343,162359,162389,162413,162439,162457,162473,162493,162499,162517,162523,162527,162529,162553,162557]
def s00379 : List ℕ := [162563,162577,162593,162629,162649,162677,162683,162703,162709,162713,162727,162739,162749,162779,162787]
def s00380 : List ℕ := [162823,162829,162839,162847,162853,162859,162889,162907,162917,162937,162947,162973,162989,163003,163019,163027,163063]
def s00381 : List ℕ := [163109,163117,163127,163129,163147,163169,163193,163199,163223,163243,163249,163259,163307,163309,163327]
def s00382 : List ℕ := [163363,163367,163393,163403,163409,163417,163433,163469,163477,163483,163487,163517,163543,163567,163573]
def s00383 : List ℕ := [163613,163627,163633,163637,163673,163679,163697,163729,163733,163753,163789,163819]
def s00384 : List ℕ := [163853,163859,163883,163909,163927,163973,163979,163987,163993,163997,164023,164039,164057,164089,164093]
def s00385 : List ℕ := [164113,164117,164147,164149,164173,164183,164209,164233,164239,164249,164267,164279,164299,164309]
def s00386 : List ℕ := [164363,164377,164387,164413,164419,164429,164443,164447,164449,164477,164503,164513,164569,164587,164599]
def s00387 : List ℕ := [164617,164623,164627,164653,164677,164683,164707,164729,164743,164767,164789,164809,164837,164839]
def s00388 : List ℕ := [164893,164953,164963,164987,164999,165047,165049,165059,165079,165083,165089,165103]
def s00389 : List ℕ := [165133,165203,165229,165233,165247,165287,165293,165313,165317,165349,165367]
def s00390 : List ℕ := [165379,165383,165397,165437,165443,165449,165457,165463,165469,165523,165527,165533,165553,165559,165569,165587,165589,165617]
def s00391 : List ℕ := [165653,165667,165673,165703,165707,165709,165713,165719,165749,165779,165799,165817,165829,165833,165857,165877,165883]
def s00392 : List ℕ := [165947,165983,166013,166027,166043,166063,166099]
def s00393 : List ℕ := [166147,166157,166169,166183,166189,166207,166219,166237,166247,166259,166273,166289,166297,166303,166319,166349,166357,166393,166399]
def s00394 : List ℕ := [166403,166409,166417,166429,166457,166487,166597,166603,166609,166613,166619,166627,166643]
def s00395 : List ℕ := [166657,166667,166679,166693,166723,166739,166783,166799,166807,166823,166843,166847,166849,166853,166867,166909]
def s00396 : List ℕ := [166919,166949,166967,166973,166979,166987,167017,167023,167033,167039,167047,167087,167099,167107,167113,167117,167119,167149,167159]
def s00397 : List ℕ := [167173,167177,167197,167249,167267,167269,167309,167317,167329,167339,167393,167407,167413,167423]
def s00398 : List ℕ := [167429,167437,167443,167449,167483,167537,167543,167593,167597,167623,167627,167633,167663,167677]
def s00399 : List ℕ := [167683,167729,167747,167759,167777,167779,167809,167863,167873,167879,167887,167899,167917]
def s00400 : List ℕ := [167953,167987,168013,168023,168037,168043,168067,168083,168089,168109,168127,168143]
def s00401 : List ℕ := [168193,168197,168227,168247,168253,168263,168269,168277,168293,168323,168347,168353,168409,168433]
def s00402 : List ℕ := [168449,168457,168463,168499,168523,168527,168533,168559,168599,168617,168629,168643,168673,168677,168697]
def s00403 : List ℕ := [168713,168719,168737,168769,168803,168863,168869,168887,168893,168899,168937,168943]
def s00404 : List ℕ := [168977,169003,169007,169009,169019,169063,169067,169069,169079,169093,169097,169129,169159,169177,169199]
def s00405 : List ℕ := [169217,169243,169249,169259,169283,169307,169313,169319,169327,169339,169343,169369,169373,169399,169409,169427]
def s00406 : List ℕ := [169483,169489,169493,169523,169553,169567,169583,169607,169633,169639,169649,169657,169667,169693,169709]
def s00407 : List ℕ := [169733,169753,169769,169777,169783,169789,169817,169823,169837,169843,169859,169889,169909,169913,169919,169937,169943,169957]
def s00408 : List ℕ := [169987,170003,170029,170047,170057,170063,170099,170123,170167,170179,170189,170197,170207,170213,170227]
def s00409 : List ℕ := [170243,170249,170263,170267,170279,170293,170299,170327,170347,170353,170363,170369,170383,170389,170393,170413,170447,170473,170483]
def s00410 : List ℕ := [170497,170503,170509,170537,170539,170557,170603,170609,170627,170633,170669,170689,170707]
def s00411 : List ℕ := [170759,170767,170773,170777,170809,170813,170827,170837,170843,170857,170873,170887,170899,170927,170957,171007]
def s00412 : List ℕ := [171023,171029,171043,171047,171049,171053,171077,171079,171103,171167,171169,171179,171203,171233,171253,171263]
def s00413 : List ℕ := [171299,171317,171329,171383,171403,171427,171439,171449,171467,171469,171473,171517]
def s00414 : List ℕ := [171529,171539,171553,171559,171583,171617,171629,171637,171653,171659,171673,171679,171697,171707,171713,171719,171733,171757,171763]
def s00415 : List ℕ := [171793,171799,171823,171827,171863,171869,171877,171889,171917,171923,171929,171937,171947,172009,172027]
def s00416 : List ℕ := [172049,172069,172079,172093,172097,172127,172147,172153,172157,172169,172199,172213,172217,172219,172223,172243,172259,172283]
def s00417 : List ℕ := [172297,172307,172343,172357,172373,172399,172423,172427,172433,172439,172489,172507,172519]
def s00418 : List ℕ := [172553,172573,172583,172589,172597,172603,172607,172633,172643,172649,172657,172663,172673,172709,172717,172759,172787]
def s00419 : List ℕ := [172807,172829,172849,172853,172859,172867,172877,172883,172933,172969,172973,172987,172999,173023,173039,173053]
def s00420 : List ℕ := [173059,173087,173099,173137,173149,173177,173183,173189,173207,173209,173249,173263,173267,173273,173293,173297,173309]
def s00421 : List ℕ := [173347,173357,173359,173429,173473,173483,173497,173539,173543,173549]
def s00422 : List ℕ := [173573,173599,173617,173629,173647,173659,173669,173683,173687,173699,173713,173729,173743,173773,173777,173779,173783,173807,173819]
def s00423 : List ℕ := [173827,173839,173867,173897,173909,173917,173923,173933,173969,173977,173993,174007,174017,174019,174049,174067,174077,174079]
def s00424 : List ℕ := [174137,174143,174157,174169,174197,174257,174259,174263,174289,174299,174329]
def s00425 : List ℕ := [174337,174347,174367,174389,174407,174413,174443,174457,174467,174469,174487,174527,174533,174569,174583]
def s00426 : List ℕ := [174599,174613,174617,174637,174649,174653,174673,174679,174703,174737,174749,174763,174767,174773,174799]
def s00427 : List ℕ := [174859,174877,174893,174907,174917,174929,174943,174959,174989,175003,175013,175039,175069,175079,175103]
def s00428 : List ℕ := [175129,175229,175267,175277,175303,175309,175327,175333,175349]
def s00429 : List ℕ := [175393,175403,175433,175447,175453,175463,175493,175499,175519,175523,175573]
def s00430 : List ℕ := [175633,175649,175663,175673,175687,175699,175709,175723,175727,175753,175757,175759,175783,175829,175837,175843,175853,175859]
def s00431 : List ℕ := [175873,175897,175909,175919,175937,175939,175949,175963,175979,175993,176017,176023,176047,176063,176089,176123]
def s00432 : List ℕ := [176129,176153,176159,176179,176207,176213,176227,176237,176243,176299,176317,176327,176329,176333,176347,176353,176357,176369,176383]
def s00433 : List ℕ := [176389,176413,176417,176419,176459,176467,176489,176497,176503,176507,176509,176537,176549,176557,176573,176599,176609,176629]
def s00434 : List ℕ := [176677,176713,176747,176753,176777,176779,176789,176797,176807,176809,176819,176849,176857,176887]
def s00435 : List ℕ := [176899,176923,176927,176933,176977,176983,176989,177007,177013,177019,177043,177109,177113,177127]
def s00436 : List ℕ := [177167,177173,177217,177223,177239,177257,177269,177283,177319,177323,177337,177347,177383]
def s00437 : List ℕ := [177409,177427,177433,177467,177473,177487,177493,177533,177539,177553,177589,177623,177647]
def s00438 : List ℕ := [177677,177679,177739,177743,177763,177797,177823,177839,177883,177887,177893,177907,177913,177917]
def s00439 : List ℕ := [177929,177943,177949,177953,177967,177979,178037,178039,178067,178069,178103,178117,178169]
def s00440 : List ℕ := [178183,178187,178207,178223,178247,178249,178259,178289,178307,178327,178333,178349,178393,178397,178403,178417]
def s00441 : List ℕ := [178439,178447,178469,178487,178489,178513,178537,178559,178567,178597,178609,178613,178627,178639,178643]
def s00442 : List ℕ := [178693,178697,178753,178757,178793,178799,178813,178817,178819,178853,178859,178877,178889,178897,178903,178907,178933,178939]
def s00443 : List ℕ := [178973,178987,179029,179033,179057,179083,179089,179099,179107,179119,179143,179167,179173]
def s00444 : List ℕ := [179203,179209,179213,179233,179243,179269,179287,179327,179357,179369,179383,179393,179407,179429,179437]
def s00445 : List ℕ := [179479,179483,179497,179519,179527,179533,179549,179563,179573,179579,179593,179603,179633,179659,179687,179689,179693]
def s00446 : List ℕ := [179717,179719,179737,179743,179749,179779,179807,179813,179819,179833,179849,179897,179899,179903,179909,179917,179923,179939,179947,179953,179957]
def s00447 : List ℕ := [179969,179989,179999,180007,180023,180043,180053,180073,180077,180097,180137,180179]
def s00448 : List ℕ := [180233,180239,180247,180259,180263,180287,180289,180307,180317,180347,180379,180413,180419,180437,180463]
def s00449 : List ℕ := [180497,180503,180533,180539,180547,180563,180569,180617,180623,180629,180647,180667,180679]
def s00450 : List ℕ := [180749,180773,180793,180797,180799,180883,180907,180959]
def s00451 : List ℕ := [181003,181019,181039,181063,181087,181123,181157,181183,181193,181199,181213,181219,181243]
def s00452 : List ℕ := [181253,181273,181277,181283,181297,181303,181387,181397,181399,181409,181439,181457,181499]
def s00453 : List ℕ := [181513,181523,181537,181549,181553,181603,181607,181609,181619,181639,181667,181669,181693,181717,181729,181739,181757,181759]
def s00454 : List ℕ := [181763,181777,181787,181789,181813,181837,181873,181889,181903,181913,181919,181927,181943,181967,181997,182009]
def s00455 : List ℕ := [182027,182029,182047,182057,182059,182089,182099,182107,182123,182129,182159,182167,182177,182179,182209,182233,182239,182243]
def s00456 : List ℕ := [182279,182297,182333,182339,182353,182387,182389,182417,182423,182443,182453,182467,182473,182489,182503,182509,182519]
def s00457 : List ℕ := [182537,182549,182579,182587,182593,182599,182603,182617,182627,182639,182653,182657,182659,182687,182713,182747,182773,182779]
def s00458 : List ℕ := [182789,182803,182813,182839,182857,182867,182893,182899,182927,182929,182933,182953,182957,182969,182999,183037]
def s00459 : List ℕ := [183047,183059,183067,183089,183119,183167,183203,183247,183259,183263,183283,183289]
def s00460 : List ℕ := [183299,183307,183317,183319,183343,183349,183373,183377,183383,183389,183437,183439,183473,183479,183487,183497,183503,183509,183523,183527]
def s00461 : List ℕ := [183569,183577,183587,183593,183637,183683,183697,183707,183709,183713,183763,183797]
def s00462 : List ℕ := [183809,183823,183829,183877,183917,183919,183943,183949,183959,183973,183979,184003,184007,184039,184057]
def s00463 : List ℕ := [184073,184087,184117,184133,184153,184157,184187,184189,184199,184259,184273,184279,184309]
def s00464 : List ℕ := [184333,184337,184369,184409,184447,184463,184477,184487,184489,184517,184523,184559,184567]
def s00465 : List ℕ := [184577,184607,184609,184627,184633,184649,184669,184687,184693,184703,184727,184733,184753,184777,184823,184829]
def s00466 : List ℕ := [184837,184843,184879,184903,184913,184949,184957,184967,184969,184993,184997,184999,185027,185057,185069,185077]
def s00467 : List ℕ := [185089,185099,185123,185137,185149,185153,185167,185177,185183,185189,185243,185299,185303,185309,185323,185327]
def s00468 : List ℕ := [185359,185363,185429,185467,185477,185483,185519,185527,185533,185543,185557,185567,185569,185593,185599]
def s00469 : List ℕ := [185677,185683,185693,185699,185707,185723,185737,185747,185749,185753,185767,185789,185797,185813,185819,185833,185849]
def s00470 : List ℕ := [185869,185873,185893,185897,185903,185917,185923,185957,185959,185987,185993,186007,186013,186019,186023,186037,186097,186103,186107]
def s00471 : List ℕ := [186113,186119,186149,186157,186163,186187,186227,186229,186239,186247,186259,186283,186299,186317,186343]
def s00472 : List ℕ := [186377,186379,186397,186419,186437,186469,186479,186569,186587,186619]
def s00473 : List ℕ := [186629,186647,186649,186653,186679,186689,186707,186709,186727,186733,186743,186757,186773,186793,186799,186859,186869,186877]
def s00474 : List ℕ := [186883,186889,186917,186947,186959,187003,187009,187027,187043,187049,187067,187073,187123,187127,187129,187133]
def s00475 : List ℕ := [187139,187163,187177,187189,187193,187217,187219,187223,187237,187277,187303,187337,187339,187349,187367,187373,187379,187387]
def s00476 : List ℕ := [187393,187417,187423,187433,187463,187469,187507,187513,187547,187559,187573,187597,187633,187637,187639]
def s00477 : List ℕ := [187669,187687,187699,187763,187787,187793,187823,187843,187877,187883,187897]
def s00478 : List ℕ := [187907,187909,187927,187963,187973,188017,188029,188107,188137,188143,188147,188159]
def s00479 : List ℕ := [188179,188189,188197,188249,188273,188299,188303,188317,188323,188333,188359,188369,188389,188407]
def s00480 : List ℕ := [188417,188437,188443,188459,188473,188483,188519,188527,188533,188563,188579,188603,188609,188653]
def s00481 : List ℕ := [188677,188687,188693,188707,188719,188729,188753,188767,188779,188827,188833,188843,188857,188863,188869,188927]
def s00482 : List ℕ := [188933,188953,188957,188983,188999,189017,189019,189043,189067,189127,189139,189149,189169]
def s00483 : List ℕ := [189187,189199,189223,189229,189239,189253,189257,189307,189337,189349,189353,189377,189389,189407,189433,189437,189439]
def s00484 : List ℕ := [189463,189467,189473,189479,189493,189509,189523,189529,189547,189559,189583,189593,189599,189613,189617,189643]
def s00485 : List ℕ := [189697,189713,189733,189743,189757,189767,189797,189799,189817,189853,189859,189877,189887,189913,189929,189947,189949]
def s00486 : List ℕ := [189967,189977,189983,189989,189997,190063,190093,190097,190147,190159,190207]
def s00487 : List ℕ := [190243,190249,190283,190297,190313,190339,190357,190369,190387,190403,190409]
def s00488 : List ℕ := [190507,190523,190529,190543,190573,190577,190579,190583,190607,190613,190633,190649,190657,190667,190669,190699,190709,190717]
def s00489 : List ℕ := [190753,190759,190763,190769,190783,190787,190793,190807,190823,190829,190837,190889,190909,190913]
def s00490 : List ℕ := [190997,191027,191033,191039,191057,191089,191099,191119,191123,191137,191143,191173,191189,191227]
def s00491 : List ℕ := [191237,191249,191297,191299,191339,191413,191447,191449,191453,191459,191467,191473]
def s00492 : List ℕ := [191497,191507,191509,191519,191533,191537,191563,191579,191599,191627,191657,191669,191677,191689,191699,191707,191717]
def s00493 : List ℕ := [191747,191749,191773,191783,191803,191827,191833,191837,191899,191903,191929,191953,191969,191977]
def s00494 : List ℕ := [192007,192013,192029,192037,192043,192047,192053,192097,192103,192113,192133,192149,192173,192187,192193,192229,192233,192239]
def s00495 : List ℕ := [192259,192263,192307,192317,192319,192323,192343,192347,192377,192383,192463,192497,192499]
def s00496 : List ℕ := [192529,192539,192547,192553,192557,192583,192587,192613,192617,192629,192637,192667,192677,192697,192737,192743,192749,192757,192767]
def s00497 : List ℕ := [192799,192817,192833,192847,192853,192859,192877,192887,192889,192923,192949,192977,192979,193003,193009,193013]
def s00498 : List ℕ := [193043,193057,193073,193093,193133,193139,193147,193153,193163,193183,193243,193247]
def s00499 : List ℕ := [193283,193327,193337,193357,193367,193373,193379,193387,193423,193433,193447,193463,193469,193493,193507,193513]
def s00500 : List ℕ := [193549,193559,193573,193577,193603,193607,193619,193649,193663,193679,193703,193723,193727,193757,193763,193789]
def s00501 : List ℕ := [193793,193799,193813,193847,193859,193873,193877,193883,193939,193943,193957,193979,193993,194003,194017,194027]
def s00502 : List ℕ := [194057,194069,194083,194087,194093,194113,194119,194149,194167,194179,194197,194203,194239,194263,194267,194269]
def s00503 : List ℕ := [194309,194323,194353,194377,194443,194479,194483,194507,194527,194543]
def s00504 : List ℕ := [194569,194609,194647,194653,194659,194683,194687,194707,194713,194717,194723,194729,194749,194767,194809,194813]
def s00505 : List ℕ := [194819,194827,194839,194863,194867,194869,194899,194917,194933,194963,194977,194989,195023,195029,195043,195047,195049,195053]
def s00506 : List ℕ := [195077,195089,195103,195137,195157,195163,195193,195197,195203,195253,195259,195277,195319]
def s00507 : List ℕ := [195329,195343,195353,195359,195389,195407,195413,195427,195443,195457,195469,195479,195493,195497,195527,195539]
def s00508 : List ℕ := [195593,195599,195659,195677,195697,195709,195733,195737,195743,195787,195809,195817]
def s00509 : List ℕ := [195863,195869,195883,195887,195893,195907,195913,195919,195929,195967,195973,195997,196003,196033,196039,196043,196073,196087]
def s00510 : List ℕ := [196117,196139,196159,196169,196177,196187,196193,196247,196277,196279,196303,196307,196337]
def s00511 : List ℕ := [196379,196387,196429,196439,196459,196477,196499,196519,196523,196543,196549,196579,196583,196597]
def s00512 : List ℕ := [9587,9613,9619,9629,9643,9649,9677,9679,9689,9697,9719,9733,9739,9743,9749,9767,9769,9787,9803,9817,9829,9833]
def s00513 : List ℕ := [9839,9857,9859,9883,9887,9907,9923,9949,9967,9973,10007,10009,10037,10039,10067,10069,10079,10093]
def s00514 : List ℕ := [10103,10139,10159,10163,10169,10177,10193,10223,10243,10247,10253,10259,10267,10273,10289,10313,10333,10343]
def s00515 : List ℕ := [10357,10369,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10513,10529,10559,10567,10589,10597]
def s00516 : List ℕ := [10607,10613,10627,10639,10657,10663,10667,10687,10709,10723,10729,10733,10739,10753,10789,10799,10837,10853,10859]
def s00517 : List ℕ := [10867,10883,10889,10903,10909,10937,10939,10957,10973,10979,10987,10993,11003,11027,11057,11059,11069,11083,11087,11093,11113,11117]
def s00518 : List ℕ := [11149,11159,11173,11177,11197,11213,11239,11243,11257,11273,11279,11287,11299,11317,11329,11353,11369]
def s00519 : List ℕ := [11383,11393,11399,11423,11437,11443,11447,11467,11483,11489,11497,11503,11519,11549,11579,11587,11593,11597,11617]
def s00520 : List ℕ := [11633,11657,11677,11689,11699,11717,11719,11743,11777,11779,11783,11789,11807,11813,11827,11839,11863]
def s00521 : List ℕ := [11887,11897,11903,11909,11923,11927,11933,11939,11953,11959,11987,12007,12043,12049,12073,12097,12107,12109,12113,12119]
def s00522 : List ℕ := [12143,12149,12157,12163,12197,12203,12227,12239,12253,12263,12269,12277,12289,12323,12329,12347,12373,12379]
def s00523 : List ℕ := [12409,12413,12433,12437,12457,12473,12487,12497,12503,12517,12527,12539,12553,12569,12577,12583,12589,12613,12619,12637,12647,12653]
def s00524 : List ℕ := [12659,12689,12697,12703,12713,12739,12743,12757,12763,12799,12809,12823,12829,12889,12893,12899,12907]
def s00525 : List ℕ := [12917,12919,12923,12953,12959,12967,12973,12979,12983,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13127,13147,13163]
def s00526 : List ℕ := [13177,13183,13187,13217,13219,13229,13249,13259,13267,13297,13309,13313,13327,13337,13339,13367,13399,13417]
def s00527 : List ℕ := [13457,13463,13469,13477,13487,13513,13523,13537,13553,13577,13597,13613,13619,13627,13633,13649]
def s00528 : List ℕ := [13679,13687,13693,13697,13709,13723,13729,13757,13759,13763,13789,13799,13807,13829,13859,13877,13879,13883,13903,13913,13933]
def s00529 : List ℕ := [13963,13967,13997,13999,14029,14033,14057,14083,14087,14107,14143,14149,14153,14159,14173,14177]
def s00530 : List ℕ := [14197,14207,14243,14249,14293,14303,14323,14327,14347,14369,14387,14389,14407,14419,14423,14437]
def s00531 : List ℕ := [14447,14449,14479,14489,14503,14533,14537,14543,14549,14557,14563,14593,14627,14629,14633,14639,14653,14657,14669,14683,14699]
def s00532 : List ℕ := [14713,14717,14737,14747,14753,14759,14767,14779,14783,14797,14813,14827,14843,14867,14869,14879,14887,14897,14923,14929,14939,14947,14957]
def s00533 : List ℕ := [14969,14983,15013,15017,15053,15073,15077,15083,15107,15137,15139,15149,15173,15187,15193]
def s00534 : List ℕ := [15217,15227,15259,15263,15269,15277,15287,15289,15299,15307,15313,15319,15329,15349,15359,15373,15377,15383,15413,15427,15439,15443,15467]
def s00535 : List ℕ := [15473,15493,15497,15527,15559,15569,15583,15619,15629,15643,15647,15649,15667,15679,15683]
def s00536 : List ℕ := [15727,15733,15737,15739,15749,15767,15773,15787,15797,15803,15809,15817,15823,15859,15877,15887,15889,15907,15919,15923,15937,15959,15973]
def s00537 : List ℕ := [16007,16033,16057,16063,16067,16069,16073,16087,16097,16103,16127,16139,16183,16187,16189,16193,16217,16223,16229]
def s00538 : List ℕ := [16249,16267,16273,16319,16333,16339,16349,16363,16369,16417,16427,16433,16447,16453,16477,16487,16493]
def s00539 : List ℕ := [16519,16529,16547,16553,16567,16573,16603,16607,16619,16633,16649,16657,16673,16693,16699,16703,16747]
def s00540 : List ℕ := [16759,16787,16823,16829,16843,16879,16883,16889,16903,16927,16937,16943,16963,16979,16987,16993]
def s00541 : List ℕ := [17027,17029,17033,17047,17053,17077,17093,17099,17107,17117,17123,17159,17167,17183,17189,17203,17207,17209,17257]
def s00542 : List ℕ := [17293,17299,17317,17327,17333,17377,17383,17387,17389,17393,17417,17419,17449,17467,17483,17489,17497,17509]
def s00543 : List ℕ := [17519,17539,17569,17573,17597,17599,17609,17623,17627,17657,17659,17669,17683,17707,17713,17729,17737,17747]
def s00544 : List ℕ := [17789,17807,17827,17837,17839,17863,17903,17909,17923,17929,17939,17957,17959,17977,17989,18013]
def s00545 : List ℕ := [18043,18047,18049,18059,18077,18097,18119,18127,18133,18143,18149,18169,18199,18217,18223,18229,18233,18253,18257,18269]
def s00546 : List ℕ := [18287,18289,18307,18313,18329,18353,18367,18379,18397,18413,18427,18433,18439,18443,18457,18493,18503,18517,18523,18539]
def s00547 : List ℕ := [18553,18583,18587,18593,18617,18637,18679,18713,18719,18743,18749,18757,18773,18787,18793,18797]
def s00548 : List ℕ := [18839,18859,18869,18899,18913,18917,18919,18947,18959,18979,19009,19013,19037]
def s00549 : List ℕ := [19069,19073,19079,19087,19139,19157,19163,19183,19207,19213,19219,19237,19249,19259,19267,19273,19289,19309]
def s00550 : List ℕ := [19319,19333,19373,19379,19387,19403,19417,19423,19427,19429,19433,19447,19457,19469,19477,19489,19507,19543,19553,19559]
def s00551 : List ℕ := [19577,19583,19597,19603,19609,19697,19699,19709,19717,19727,19739,19753,19759,19763,19777,19793,19813,19819]
def s00552 : List ℕ := [19843,19853,19867,19889,19913,19919,19927,19937,19949,19963,19973,19979,19997,20023,20029,20047,20063]
def s00553 : List ℕ := [20089,20107,20113,20117,20123,20143,20147,20149,20173,20177,20183,20219,20233,20249,20269,20287,20297,20323,20327]
def s00554 : List ℕ := [20347,20353,20357,20359,20369,20389,20393,20399,20407,20443,20477,20479,20483,20507,20509,20533,20543,20549,20563]
def s00555 : List ℕ := [20593,20599,20627,20663,20693,20717,20719,20743,20747,20749,20753,20759,20773,20789,20807]
def s00556 : List ℕ := [20849,20857,20873,20879,20887,20897,20899,20903,20929,20939,20947,20959,20963,20983,21017,21019,21023,21059,21067,21089]
def s00557 : List ℕ := [21107,21139,21143,21157,21163,21169,21179,21187,21193,21227,21247,21269,21277,21283,21313,21317,21323,21347]
def s00558 : List ℕ := [21377,21379,21383,21397,21407,21419,21433,21467,21487,21493,21499,21503,21517,21529,21559,21563,21569,21577,21587,21589,21599,21613]
def s00559 : List ℕ := [21617,21647,21649,21673,21683,21713,21737,21739,21757,21767,21773,21787,21799,21803,21817,21839,21859]
def s00560 : List ℕ := [21893,21929,21937,21943,21977,21997,22003,22013,22027,22037,22039,22063,22073,22079,22109,22123]
def s00561 : List ℕ := [22129,22133,22147,22153,22157,22159,22189,22193,22229,22247,22259,22273,22277,22279,22283,22303,22307,22343,22349,22367,22369]
def s00562 : List ℕ := [22397,22409,22433,22447,22453,22469,22483,22549,22567,22573,22613,22637]
def s00563 : List ℕ := [22639,22643,22669,22697,22699,22709,22717,22727,22739,22769,22777,22783,22787,22807,22817,22853,22859,22877]
def s00564 : List ℕ := [22907,22937,22943,22963,22973,22993,23003,23017,23027,23029,23039,23057,23059,23063,23099,23117,23143]
def s00565 : List ℕ := [23159,23167,23173,23197,23203,23209,23227,23269,23279,23293,23297,23327,23333,23339,23357,23369,23399]
def s00566 : List ℕ := [23417,23447,23459,23473,23497,23509,23537,23539,23549,23557,23567,23593,23599,23603,23609,23623,23627,23629,23633]
def s00567 : List ℕ := [23663,23669,23677,23687,23689,23719,23743,23747,23753,23773,23789,23813,23819,23827,23833,23857,23873,23879,23887,23893,23899,23909,23917]
def s00568 : List ℕ := [23929,23957,23977,23993,24007,24019,24023,24029,24043,24049,24077,24083,24097,24103,24109,24113,24133,24137,24169]
def s00569 : List ℕ := [24179,24203,24223,24229,24239,24247,24317,24329,24337,24359,24373,24407,24419]
def s00570 : List ℕ := [24439,24443,24469,24473,24499,24509,24517,24527,24533,24547,24593,24623,24659,24677,24683]
def s00571 : List ℕ := [24697,24709,24733,24749,24763,24767,24793,24799,24809,24847,24859,24877,24907,24917,24919]
def s00572 : List ℕ := [24943,24953,24967,24977,24979,24989,25013,25033,25037,25057,25073,25087,25097,25117,25147,25153,25163,25169,25183,25189]
def s00573 : List ℕ := [25219,25237,25243,25247,25253,25303,25307,25309,25339,25343,25349,25357,25367,25373,25409,25423,25439,25447,25453]
def s00574 : List ℕ := [25457,25463,25469,25523,25537,25577,25579,25583,25589,25609,25633,25639,25643,25657,25667,25673,25679,25693,25703]
def s00575 : List ℕ := [25717,25733,25747,25759,25763,25793,25799,25819,25847,25849,25867,25873,25889,25903,25913,25919,25933,25939]
def s00576 : List ℕ := [25969,25997,25999,26003,26017,26029,26053,26083,26099,26107,26119,26153,26177,26183,26189,26203,26209]
def s00577 : List ℕ := [26227,26237,26263,26267,26293,26297,26309,26339,26347,26357,26387,26393,26399,26407,26417,26423,26437,26449,26459]
def s00578 : List ℕ := [26479,26489,26497,26513,26539,26557,26573,26597,26627,26633,26647,26669,26683,26687,26693,26699,26713,26717,26723,26729]
def s00579 : List ℕ := [26737,26777,26783,26813,26833,26839,26849,26863,26879,26893,26903,26927,26947,26953,26959,26987]
def s00580 : List ℕ := [26993,27017,27043,27059,27067,27073,27077,27103,27107,27109,27127,27143,27179,27197,27239]
def s00581 : List ℕ := [27253,27259,27277,27283,27299,27329,27367,27397,27407,27409,27427,27437,27449,27457,27479,27487]
def s00582 : List ℕ := [27509,27527,27529,27539,27583,27617,27647,27653,27673,27689,27697,27733,27737,27739,27743,27749]
def s00583 : List ℕ := [27763,27767,27773,27793,27799,27803,27809,27817,27823,27827,27883,27893,27917,27919,27943,27947,27953,27967,27997]
def s00584 : List ℕ := [28019,28027,28057,28069,28087,28097,28099,28109,28123,28163,28183,28219,28229]
def s00585 : List ℕ := [28277,28279,28283,28297,28307,28309,28319,28349,28387,28393,28403,28409,28429,28433,28439,28447,28463,28477,28499,28513,28517]
def s00586 : List ℕ := [28537,28547,28549,28559,28573,28579,28597,28603,28607,28619,28627,28643,28649,28657,28669,28687,28703,28723,28729]
def s00587 : List ℕ := [5279,5297,5303,5309,5323,5333,5347,5387,5393,5399,5413,5417,5419,5437,5443,5449,5477,5479,5483,5503,5507,5519,5527]
def s00588 : List ℕ := [5557,5563,5569,5573,5623,5639,5647,5653,5657,5659,5669,5683,5689,5693,5717,5737,5743,5749,5779,5783]
def s00589 : List ℕ := [5807,5813,5827,5839,5843,5857,5867,5869,5879,5897,5903,5923,5927,5939,5953,5987,6007,6029,6037,6043]
def s00590 : List ℕ := [6047,6067,6073,6079,6089,6113,6133,6143,6163,6173,6197,6199,6203,6217,6229,6247,6263,6269,6277,6287,6299]
def s00591 : List ℕ := [6317,6323,6329,6337,6343,6353,6367,6373,6379,6389,6397,6449,6469,6473,6547,6553]
def s00592 : List ℕ := [6569,6577,6599,6607,6619,6637,6653,6659,6673,6679,6689,6703,6709,6719,6737,6763,6779,6793,6803]
def s00593 : List ℕ := [6823,6827,6829,6833,6857,6863,6883,6899,6907,6917,6947,6949,6959,6967,6977,6983,6997,7013,7019,7027,7043,7057,7069]
def s00594 : List ℕ := [7079,7103,7109,7127,7129,7159,7177,7187,7193,7207,7213,7219,7229,7237,7247,7253,7283,7297,7307,7309]
def s00595 : List ℕ := [7333,7349,7369,7393,7417,7433,7457,7459,7477,7487,7489,7499,7507,7517,7523,7529,7537,7547,7559,7573,7577]
def s00596 : List ℕ := [7589,7603,7607,7639,7643,7649,7669,7673,7687,7699,7703,7717,7723,7727,7757,7759,7789,7793,7817,7823,7829]
def s00597 : List ℕ := [7853,7867,7873,7877,7879,7883,7907,7919,7927,7933,7937,7949,7963,7993,8009,8017,8039,8053,8069,8087,8089]
def s00598 : List ℕ := [8117,8123,8147,8167,8179,8209,8219,8233,8237,8243,8269,8273,8287,8293,8317,8329]
def s00599 : List ℕ := [8353,8363,8369,8377,8387,8389,8419,8423,8429,8443,8447,8513,8527,8537,8539,8543,8563,8573,8597,8599]
def s00600 : List ℕ := [8623,8627,8629,8647,8663,8669,8677,8689,8693,8699,8707,8713,8719,8737,8747,8753,8779,8783,8803,8819,8837,8839,8849]
def s00601 : List ℕ := [8863,8867,8887,8893,8923,8929,8933,8963,8969,8999,9007,9013,9029,9043,9049,9059,9067,9103,9109]
def s00602 : List ℕ := [9127,9133,9137,9157,9173,9187,9199,9203,9209,9227,9239,9257,9277,9293,9319,9323,9337,9343,9349]
def s00603 : List ℕ := [9377,9397,9403,9413,9433,9437,9439,9463,9467,9473,9479,9497,9533,9539,9547,9587,9613,9619,9629]
def s00604 : List ℕ := [9643,9649,9677,9679,9689,9697,9719,9733,9739,9743,9749,9767,9769,9787,9803,9817,9829,9833,9839,9857,9859,9883]
def s00605 : List ℕ := [9887,9907,9923,9949,9967,9973,10007,10009,10037,10039,10067,10069,10079,10093,10103,10139]
def s00606 : List ℕ := [10159,10163,10169,10177,10193,10243,10247,10253,10259,10267,10273,10289,10313,10333,10343,10357,10369]
def s00607 : List ℕ := [10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10513,10529,10559,10567,10589,10597,10607,10613,10627,10639]
def s00608 : List ℕ := [10657,10663,10667,10687,10709,10723,10729,10733,10739,10753,10789,10799,10837,10853,10859,10867,10883,10889,10903,10909]
def s00609 : List ℕ := [10937,10939,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11083,11087,11093,11113,11117,11149,11159]
def s00610 : List ℕ := [11173,11177,11197,11213,11239,11243,11257,11273,11279,11287,11317,11329,11353,11369,11383,11393,11399]
def s00611 : List ℕ := [11423,11437,11443,11447,11467,11483,11489,11497,11503,11519,11549,11579,11587,11593,11597,11617,11633,11657,11677]
def s00612 : List ℕ := [11689,11699,11717,11719,11743,11777,11779,11783,11789,11807,11813,11827,11839,11863,11887,11897,11903,11909,11923,11927,11933]
def s00613 : List ℕ := [11939,11953,11959,11987,12007,12043,12049,12073,12097,12107,12109,12113,12119,12143,12149,12157,12163]
def s00614 : List ℕ := [12197,12203,12227,12239,12253,12263,12269,12277,12289,12323,12329,12347,12373,12379,12409,12413,12433,12437]
def s00615 : List ℕ := [12457,12473,12487,12497,12503,12517,12527,12539,12553,12569,12577,12583,12589,12613,12619,12637,12647,12653,12659,12689,12697]
def s00616 : List ℕ := [12703,12713,12739,12743,12757,12763,12799,12809,12823,12829,12889,12893,12899,12907,12917,12919,12923,12953]
def s00617 : List ℕ := [12959,12967,12973,12979,12983,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13127,13147,13163,13177,13183,13187]
def s00618 : List ℕ := [13217,13219,13229,13249,13259,13267,13297,13309,13313,13327,13337,13339,13367,13399,13417,13457,13463,13469]
def s00619 : List ℕ := [13477,13487,13513,13523,13537,13553,13577,13597,13613,13619,13627,13633,13649,13679,13687,13693,13697,13709,13723]
def s00620 : List ℕ := [13729,13757,13759,13763,13789,13799,13807,13829,13859,13877,13879,13883,13903,13913,13933,13963,13967]
def s00621 : List ℕ := [13997,13999,14029,14033,14057,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207]
def s00622 : List ℕ := [14243,14249,14293,14303,14323,14327,14347,14369,14387,14389,14407,14419,14423,14437,14447,14449,14479,14489]
def s00623 : List ℕ := [14503,14533,14537,14543,14549,14557,14563,14593,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14737,14747]
def s00624 : List ℕ := [14753,14759,14767,14779,14783,14797,14813,14827,14843,14867,14869,14879,14887,14897,14923,14929,14939,14947,14957,14969,14983]
def s00625 : List ℕ := [15013,15017,15053,15073,15077,15083,15107,15137,15139,15149,15173,15187,15193,15217,15227,15259]
def s00626 : List ℕ := [15263,15269,15277,15287,15289,15299,15307,15313,15319,15329,15349,15359,15373,15377,15383,15413,15427,15439,15443,15467,15473,15493,15497]
def s00627 : List ℕ := [15527,15559,15569,15583,15619,15629,15643,15647,15649,15667,15679,15683,15727,15733,15737,15739,15749,15767,15773]
def s00628 : List ℕ := [15787,15797,15803,15809,15817,15823]
def s00629 : List ℕ := [3373,3389,3407,3413,3433,3449,3457,3463,3467,3499,3517,3527,3529,3533,3539,3547,3557,3559,3583,3593,3607,3613,3617]
def s00630 : List ℕ := [3623,3637,3643,3659,3677,3697,3709,3719,3727,3733,3739,3767,3769,3779,3793,3797,3803,3823,3833,3847,3853,3863]
def s00631 : List ℕ := [3889,3907,3917,3919,3923,3929,3943,3947,3967,3989,4003,4007,4019,4027,4049,4057,4073,4079,4093,4099,4127,4129]
def s00632 : List ℕ := [4133,4139,4153,4157,4159,4177,4219,4229,4243,4253,4259,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373]
def s00633 : List ℕ := [4397,4409,4423,4447,4457,4463,4483,4493,4507,4513,4517,4519,4547,4549,4567,4583,4597,4603,4637,4639,4643]
def s00634 : List ℕ := [4649,4657,4663,4673,4679,4703,4723,4729,4733,4759,4783,4787,4789,4793,4799,4813,4817,4877,4889]
def s00635 : List ℕ := [4903,4909,4919,4933,4937,4943,4957,4967,4969,4973,4993,5003,5009,5023,5039,5059,5077,5087,5099,5107,5113,5119,5147,5153]
def s00636 : List ℕ := [5167,5179,5189,5197,5209,5227,5233,5273,5279,5297,5303,5309,5323,5333,5347,5387,5393,5399]
def s00637 : List ℕ := [5413,5417,5419,5437,5443,5449,5477,5479,5483,5503,5507,5519,5527,5557,5563,5569,5573,5623,5639,5647,5653,5657,5659]
def s00638 : List ℕ := [5669,5683,5689,5693,5717,5737,5743,5749,5779,5783,5807,5813,5827,5839,5843,5857,5867,5869,5879,5897,5903,5923]
def s00639 : List ℕ := [5927,5939,5953,5987,6007,6029,6037,6043,6047,6067,6073,6079,6089,6113,6133,6143,6163,6173]
def s00640 : List ℕ := [6197,6199,6203,6217,6229,6247,6263,6269,6277,6287,6299,6317,6323,6329,6337,6343,6353,6367,6373,6379,6389,6397]
def s00641 : List ℕ := [6449,6469,6473,6547,6553,6569,6577,6599,6607,6619,6637,6653,6659,6673,6679,6689]
def s00642 : List ℕ := [6703,6709,6719,6737,6763,6779,6793,6803,6823,6827,6829,6833,6857,6863,6883,6899,6907,6917,6947]
def s00643 : List ℕ := [6949,6959,6967,6977,6983,6997,7013,7019,7027,7043,7057,7069,7079,7103,7109,7127,7129,7159,7177,7187,7193]
def s00644 : List ℕ := [7207,7213,7219,7229,7237,7247,7253,7283,7297,7307,7309,7333,7349,7369,7393,7417,7433,7457,7459]
def s00645 : List ℕ := [7477,7487,7489,7499,7507,7517,7523,7529,7537,7547,7559,7573,7577,7589,7603,7607,7639,7643,7649,7669,7673,7687,7699,7703]
def s00646 : List ℕ := [7717,7723,7727,7759,7789,7793,7817,7823,7829,7853,7867,7873,7877,7879,7883,7907,7919,7927,7933,7937,7949,7963]
def s00647 : List ℕ := [7993,8009,8017,8039,8053,8069,8087,8089,8117,8123,8147,8167,8179,8209,8219]
def s00648 : List ℕ := [8233,8237,8243,8269,8273,8287,8293,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8443,8447]
def s00649 : List ℕ := [8513,8527,8537,8539,8543,8563,8573,8597,8599,8609,8623,8627,8629,8647,8663,8669,8677,8689,8693,8699,8707,8713,8719,8737]
def s00650 : List ℕ := [8747,8753,8779,8783,8803,8819,8837,8839,8849,8863,8867,8887,8893,8923,8929,8933,8963,8969]
def s00651 : List ℕ := [8999,9007,9013,9029,9043,9049,9059,9067,9103,9109,9127,9133,9137,9157,9173,9187,9199,9203,9209,9227,9239]
def s00652 : List ℕ := [9257,9277,9293,9319,9323,9337,9343,9349,9377,9397,9403,9413,9433,9437,9439,9463,9467,9473,9479,9497]
def s00653 : List ℕ := [9533,9539,9547,9587,9613,9619,9629,9643,9649,9677,9679,9689,9697,9719,9733,9739,9743,9749]
def s00654 : List ℕ := [9767,9769,9787,9803,9817,9829,9833,9839,9857,9859,9883,9887,9907,9923,9949,9967,10007,10009]
def s00655 : List ℕ := [10037,10039,10067,10069,10079]
def s00656 : List ℕ := [2677,2683,2689,2693,2699,2707,2713,2719,2729,2749,2753,2767,2777,2797,2803,2819,2833,2837,2843,2879,2887,2897,2903,2909,2917,2927]
def s00657 : List ℕ := [2939,2953,2957,2963,2969,2999,3019,3023,3037,3049,3067,3079,3083,3089,3109,3119,3137,3167,3169]
def s00658 : List ℕ := [3187,3203,3209,3217,3229,3253,3257,3259,3307,3313,3319,3323,3329,3343,3347,3359,3373,3389,3407,3413,3433]
def s00659 : List ℕ := [3449,3457,3463,3467,3499,3517,3527,3529,3533,3539,3547,3557,3559,3583,3593,3607,3613,3617,3623,3637,3643,3659,3677,3697]
def s00660 : List ℕ := [3709,3719,3727,3733,3739,3767,3769,3779,3793,3797,3803,3823,3833,3847,3853,3863,3889,3907,3917,3919,3923,3929,3943,3947]
def s00661 : List ℕ := [3967,3989,4003,4007,4019,4027,4049,4057,4073,4079,4093,4099,4127,4129,4133,4139,4153,4157,4159,4177]
def s00662 : List ℕ := [4219,4229,4243,4253,4259,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4397,4409,4423,4447,4457,4463]
def s00663 : List ℕ := [4483,4493,4507,4513,4517,4519,4547,4549,4567,4583,4597,4603,4637,4639,4643,4649,4657,4663,4673,4679,4703]
def s00664 : List ℕ := [4723,4729,4733,4759,4783,4787,4789,4793,4799,4813,4817,4877,4889,4903,4909,4919,4933,4937,4943,4957,4967,4969,4973]
def s00665 : List ℕ := [4987,4993,5003,5009,5023,5039,5059,5077,5087,5099,5107,5113,5119,5147,5153,5167,5179,5189,5197,5209,5227,5233]
def s00666 : List ℕ := [5273,5279,5297,5303,5309,5323,5333,5347,5387,5393,5399,5413,5417,5419,5437,5443,5449,5477,5479,5483]
def s00667 : List ℕ := [5503,5507,5519,5527,5557,5563,5569,5573,5623,5639,5647,5653,5657,5659,5669,5683,5689,5693,5717,5737,5743]
def s00668 : List ℕ := [5749,5779,5783,5807,5813,5827,5839,5843,5857,5867,5869,5879,5897,5903,5923,5927,5939,5953,5987]
def s00669 : List ℕ := [6007,6029,6037,6043,6047,6067,6073,6079,6089,6113,6133,6143,6163,6173,6197,6199,6203,6217,6229,6247]
def s00670 : List ℕ := [6263,6269,6277,6287,6299,6317,6323,6329,6337,6343,6353,6367,6373,6379,6389,6397,6449,6469,6473]
def s00671 : List ℕ := [6547,6553,6569,6577,6599,6607,6619,6637,6653,6659,6673,6679,6689,6703,6709,6719,6737,6763]
def s00672 : List ℕ := [6779,6803,6823,6827,6829,6833,6857,6863,6883,6899,6907,6917,6947,6949,6959,6967,6977,6983,6997,7013,7019]
def s00673 : List ℕ := [7027,7043,7057,7069,7079,7103,7109,7127,7129,7159,7177,7187,7193,7207,7213,7219,7229,7237,7247,7253]
def s00674 : List ℕ := [7283,7297,7307,7309,7333,7349,7369,7393,7417,7433,7457,7459,7477,7487,7489,7499,7507,7517,7523,7529,7537]
def s00675 : List ℕ := [7547,7559,7573,7577,7589,7603,7607,7639,7643,7649,7669,7673,7687,7699,7703,7717,7723,7727,7757,7759,7789,7793]
def s00676 : List ℕ := [7817,7823,7829,7853,7867,7873,7877,7879,7883,7907,7919,7927,7933,7937,7949,7963,7993,8009,8017]
def s00677 : List ℕ := [2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2239,2243,2267,2269,2273]
def s00678 : List ℕ := [2287,2293,2297,2309,2333,2339,2357,2377,2383,2389,2393,2399,2417,2423,2437,2447,2459,2467,2473,2477,2503]
def s00679 : List ℕ := [2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677,2683,2689,2693,2699,2707,2713,2719,2729,2749,2753,2767,2777]
def s00680 : List ℕ := [2797,2803,2819,2833,2837,2843,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2999,3019,3023,3037]
def s00681 : List ℕ := [3049,3067,3079,3083,3089,3109,3119,3137,3167,3169,3187,3203,3209,3217,3229,3253,3257,3259]
def s00682 : List ℕ := [3307,3313,3319,3323,3329,3343,3347,3359,3373,3389,3407,3413,3433,3449,3457,3463,3467,3499,3527,3529,3533,3539,3547]
def s00683 : List ℕ := [3557,3559,3583,3593,3607,3613,3617,3623,3637,3643,3659,3677,3697,3709,3719,3727,3733,3739,3767,3769,3779,3793,3797,3803]
def s00684 : List ℕ := [3823,3833,3847,3853,3863,3889,3907,3917,3919,3923,3929,3943,3947,3967,3989,4003,4007,4019,4027,4049,4057]
def s00685 : List ℕ := [4073,4079,4093,4099,4127,4129,4133,4139,4153,4157,4159,4177,4219,4229,4243,4253,4259,4273,4283,4289,4297]
def s00686 : List ℕ := [4327,4337,4339,4349,4357,4363,4373,4397,4409,4423,4447,4457,4463,4483,4493,4507,4513,4517,4519,4547,4549,4567]
def s00687 : List ℕ := [4583,4597,4603,4637,4639,4643,4649,4657,4663,4673,4679,4703,4723,4729,4733,4759,4783,4787,4789,4793,4799,4813,4817]
def s00688 : List ℕ := [4877,4889,4903,4909,4919,4933,4937,4943,4957,4967,4969,4973,4987,4993,5003,5009,5023,5039,5059,5077,5087]
def s00689 : List ℕ := [5099,5107,5113,5119,5147,5153,5167,5179,5189,5197,5209,5227,5233,5273,5279,5297,5303,5309,5323,5333,5347]
def s00690 : List ℕ := [5387,5393,5399,5413,5417,5419,5437,5443,5449,5477,5479,5483,5503,5507,5519,5527,5557,5563,5569,5573]
def s00691 : List ℕ := [5623,5639,5647,5653,5657,5659,5669,5683,5689,5693,5717,5737,5743,5749,5779,5783,5807,5813,5827,5839,5843,5857]
def s00692 : List ℕ := [5867,5869,5879,5897,5903,5923,5927,5939,5953,5987,6007,6029,6037,6043,6047]
def s00693 : List ℕ := [1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657]
def s00694 : List ℕ := [1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1889,1907,1913]
def s00695 : List ℕ := [1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153]
def s00696 : List ℕ := [2179,2203,2207,2213,2237,2239,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339,2357,2377,2383,2389,2393,2399,2417,2423]
def s00697 : List ℕ := [2437,2447,2459,2467,2473,2477,2503,2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677]
def s00698 : List ℕ := [2683,2689,2693,2699,2707,2713,2719,2729,2749,2753,2767,2777,2797,2803,2819,2833,2837,2843,2879,2887,2897,2903,2909,2917,2927]
def s00699 : List ℕ := [2939,2953,2957,2963,2969,2999,3019,3023,3037,3049,3067,3079,3083,3089,3109,3119,3137,3167,3169,3187]
def s00700 : List ℕ := [3203,3209,3217,3229,3253,3257,3259,3307,3313,3319,3323,3329,3343,3347,3359,3373,3389,3407,3413,3433,3449]
def s00701 : List ℕ := [3457,3463,3467,3499,3517,3527,3529,3533,3539,3547,3557,3559,3583,3593,3607,3613,3617,3623,3637,3643,3659,3677,3697]
def s00702 : List ℕ := [3709,3719,3727,3733,3739,3767,3769,3779,3793,3797,3803,3823,3833,3847,3853,3863,3889,3907,3917,3919,3923,3929,3943,3947]
def s00703 : List ℕ := [3967,3989,4003,4007,4019,4027,4049,4057,4073,4079,4093,4099,4127,4129,4133,4139,4153,4157,4159,4177]
def s00704 : List ℕ := [1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579]
def s00705 : List ℕ := [1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823]
def s00706 : List ℕ := [1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089]
def s00707 : List ℕ := [2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2239,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339]
def s00708 : List ℕ := [2357,2377,2383,2389,2393,2399,2417,2423,2437,2447,2459,2467,2473,2477,2503,2539,2543,2549,2557,2579,2593]
def s00709 : List ℕ := [2609,2617,2633,2647,2657,2659,2663,2677,2683,2689,2693,2699,2707,2713,2719,2729,2749,2753,2767,2777,2797,2803,2819,2833,2837,2843]
def s00710 : List ℕ := [2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2999,3019,3023,3037,3049,3067,3079,3083,3089,3109]
def s00711 : List ℕ := [3119,3137,3167,3169,3187,3203,3209,3217,3229,3253,3257,3259,3307,3313,3319,3323,3329,3343,3347,3359,3373]
def s00712 : List ℕ := [3389,3407,3413,3433,3449,3457,3463,3467,3499,3517,3527,3529,3533,3539,3547,3557,3559,3583,3593,3607,3613,3617,3623]
def s00713 : List ℕ := [3637,3643,3659,3677,3697,3709,3719,3727,3733,3739,3767,3769,3779,3793,3797,3803,3823,3833,3847,3853,3863]
def s00714 : List ℕ := [3889,3907,3917,3919,3923,3929,3943,3947,3967]
def s00715 : List ℕ := [1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307]
def s00716 : List ℕ := [1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567]
def s00717 : List ℕ := [1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823]
def s00718 : List ℕ := [1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083]
def s00719 : List ℕ := [2087,2089,2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2239,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339]
def s00720 : List ℕ := [2357,2377,2383,2389,2393,2399,2417,2423,2437,2447,2459,2467,2473,2477,2503,2539,2543,2549,2557,2579,2593]
def s00721 : List ℕ := [2609,2617,2633,2647,2657,2659,2663,2677,2683,2689,2693,2699,2707,2713,2719,2729,2749,2753,2767,2777,2797,2803,2819,2833,2837,2843]
def s00722 : List ℕ := [2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2999,3019,3023,3037,3049,3067,3079,3083,3089,3109]
def s00723 : List ℕ := [3119,3137,3167,3169]
def s00724 : List ℕ := [977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229]
def s00725 : List ℕ := [1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483]
def s00726 : List ℕ := [1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733]
def s00727 : List ℕ := [1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997]
def s00728 : List ℕ := [1999,2003,2017,2027,2029,2039,2053,2063,2069,2087,2089,2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2239,2243]
def s00729 : List ℕ := [2267,2269,2273,2287,2293,2297,2309,2333,2339,2357,2377,2383,2389,2393,2399,2417,2423,2437,2447,2459,2467,2473,2477,2503]
def s00730 : List ℕ := [2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677,2683,2689,2693,2699,2707,2713,2719,2729,2749,2753]
def s00731 : List ℕ := [2767,2797,2803,2819,2833,2837,2843,2879,2887,2897,2903,2909,2917]
def s00732 : List ℕ := [967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213]
def s00733 : List ℕ := [1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459]
def s00734 : List ℕ := [1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723]
def s00735 : List ℕ := [1733,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979]
def s00736 : List ℕ := [1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153,2179,2203,2207,2213,2237]
def s00737 : List ℕ := [2239,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339,2357,2377,2383,2389,2393,2399,2417,2423,2437,2447,2459,2467,2473,2477]
def s00738 : List ℕ := [2503,2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677,2683,2689,2693,2699,2707,2713,2719,2729,2749]
def s00739 : List ℕ := [2753,2767,2777,2797,2803,2819,2833,2837,2843]
def s00740 : List ℕ := [929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00741 : List ℕ := [1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439]
def s00742 : List ℕ := [1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693]
def s00743 : List ℕ := [1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949]
def s00744 : List ℕ := [1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153,2179,2203,2207]
def s00745 : List ℕ := [2213,2237,2239,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339,2357,2377,2383,2389,2393,2399,2417,2423,2437,2447,2459]
def s00746 : List ℕ := [2467,2473,2477,2503,2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677,2683,2689,2693,2699,2707,2713,2719]
def s00747 : List ℕ := [2729,2749,2753,2767,2777]
def s00748 : List ℕ := [907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129]
def s00749 : List ℕ := [1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373,1399]
def s00750 : List ℕ := [1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657]
def s00751 : List ℕ := [1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913]
def s00752 : List ℕ := [1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153]
def s00753 : List ℕ := [2179,2203,2207,2213,2237,2239,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339,2357,2377,2383,2389,2393,2399,2417,2423]
def s00754 : List ℕ := [2437,2447,2459,2467,2473,2477,2503,2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663]
def s00755 : List ℕ := [853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097]
def s00756 : List ℕ := [1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00757 : List ℕ := [1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609]
def s00758 : List ℕ := [1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867]
def s00759 : List ℕ := [1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113]
def s00760 : List ℕ := [2129,2137,2153,2179,2207,2213,2237,2239,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339,2357,2377]
def s00761 : List ℕ := [2383,2389,2393,2399,2417,2423,2437,2447,2459,2467,2473,2477,2503]
def s00762 : List ℕ := [823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00763 : List ℕ := [1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00764 : List ℕ := [1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1499,1523,1543,1549,1553,1559,1567,1579]
def s00765 : List ℕ := [1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823]
def s00766 : List ℕ := [1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089]
def s00767 : List ℕ := [2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2243,2267,2269,2273,2287,2293,2297,2309,2333,2339]
def s00768 : List ℕ := [2357,2377,2383,2389,2393,2399,2417,2423,2437]
def s00769 : List ℕ := [787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039]
def s00770 : List ℕ := [1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297]
def s00771 : List ℕ := [1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553]
def s00772 : List ℕ := [1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789]
def s00773 : List ℕ := [1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2053,2063]
def s00774 : List ℕ := [2069,2083,2087,2089,2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2239,2243,2267,2269,2273,2287,2293,2297,2309]
def s00775 : List ℕ := [2333,2339,2357]
def s00776 : List ℕ := [773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019]
def s00777 : List ℕ := [1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279]
def s00778 : List ℕ := [1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523]
def s00779 : List ℕ := [1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789]
def s00780 : List ℕ := [1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039]
def s00781 : List ℕ := [2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2239,2243,2267,2269,2273,2287,2293,2297]
def s00782 : List ℕ := []
def s00783 : List ℕ := [757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997]
def s00784 : List ℕ := [1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249]
def s00785 : List ℕ := [1277,1279,1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499]
def s00786 : List ℕ := [1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759]
def s00787 : List ℕ := [1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997,1999,2003,2017]
def s00788 : List ℕ := [2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153,2179,2203,2207,2213,2237,2239]
def s00789 : List ℕ := [719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967]
def s00790 : List ℕ := [977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229]
def s00791 : List ℕ := [1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483]
def s00792 : List ℕ := [1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733]
def s00793 : List ℕ := [1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1979,1987,1993,1997]
def s00794 : List ℕ := [1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2153]
def s00795 : List ℕ := [659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,853,857,859,863,877,883,887,907]
def s00796 : List ℕ := [929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00797 : List ℕ := [1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423]
def s00798 : List ℕ := [1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1657,1663,1669]
def s00799 : List ℕ := [1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1933]
def s00800 : List ℕ := [1949]
def s00801 : List ℕ := [643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877]
def s00802 : List ℕ := [883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129]
def s00803 : List ℕ := [1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373]
def s00804 : List ℕ := [1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637]
def s00805 : List ℕ := [1657,1663,1669,1693,1697,1699,1709,1723,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873]
def s00806 : List ℕ := [617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863]
def s00807 : List ℕ := [877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117]
def s00808 : List ℕ := [1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319,1367,1373]
def s00809 : List ℕ := [1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627]
def s00810 : List ℕ := [1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1787,1789,1823]
def s00811 : List ℕ := [599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839]
def s00812 : List ℕ := [853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103]
def s00813 : List ℕ := [1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00814 : List ℕ := [1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613]
def s00815 : List ℕ := [1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777]
def s00816 : List ℕ := [587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829]
def s00817 : List ℕ := [839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087]
def s00818 : List ℕ := [1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00819 : List ℕ := [1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597]
def s00820 : List ℕ := [1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709,1723,1733]
def s00821 : List ℕ := [577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827]
def s00822 : List ℕ := [829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00823 : List ℕ := [1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00824 : List ℕ := [1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583]
def s00825 : List ℕ := [1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693,1697,1699,1709]
def s00826 : List ℕ := [569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809]
def s00827 : List ℕ := [823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00828 : List ℕ := [1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00829 : List ℕ := [1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583]
def s00830 : List ℕ := [1597,1607,1609,1613,1619,1627,1637,1657,1663,1669,1693]
def s00831 : List ℕ := [557,563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797]
def s00832 : List ℕ := [809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049]
def s00833 : List ℕ := [1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307]
def s00834 : List ℕ := [1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567]
def s00835 : List ℕ := [1579,1583,1597,1607,1609,1613,1619,1627,1637]
def s00836 : List ℕ := [547,557,563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787]
def s00837 : List ℕ := [797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049]
def s00838 : List ℕ := [1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303]
def s00839 : List ℕ := [1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543,1549,1553,1559]
def s00840 : List ℕ := [1567,1579,1583,1597,1607,1609,1613]
def s00841 : List ℕ := [547,557,563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773]
def s00842 : List ℕ := [787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033]
def s00843 : List ℕ := [1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289]
def s00844 : List ℕ := [1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543]
def s00845 : List ℕ := [1549,1553,1559,1567]
def s00846 : List ℕ := [523,547,557,563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773]
def s00847 : List ℕ := [787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019]
def s00848 : List ℕ := [1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283]
def s00849 : List ℕ := [1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523,1543]
def s00850 : List ℕ := [1549,1553,1559]
def s00851 : List ℕ := [523,547,557,563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769]
def s00852 : List ℕ := [773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013]
def s00853 : List ℕ := [1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279]
def s00854 : List ℕ := [1283,1289,1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499,1523]
def s00855 : List ℕ := []
def s00856 : List ℕ := [547,557,563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773]
def s00857 : List ℕ := [787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033]
def s00858 : List ℕ := [1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289]
def s00859 : List ℕ := [1297,1303,1307,1319,1367,1373,1399,1409,1423,1427,1433,1439,1447,1453,1459,1483,1487,1489,1493,1499]
def s00860 : List ℕ := [557,563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797]
def s00861 : List ℕ := [809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049]
def s00862 : List ℕ := [1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307]
def s00863 : List ℕ := [1319,1367,1373,1399,1409,1423,1427,1433,1439]
def s00864 : List ℕ := [563,569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809]
def s00865 : List ℕ := [823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00866 : List ℕ := [1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00867 : List ℕ := [1367,1373,1399,1409]
def s00868 : List ℕ := [569,577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809]
def s00869 : List ℕ := [823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00870 : List ℕ := [1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00871 : List ℕ := [1367,1373,1399]
def s00872 : List ℕ := [577,587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823]
def s00873 : List ℕ := [827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00874 : List ℕ := [1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00875 : List ℕ := [1367,1373]
def s00876 : List ℕ := [587,593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829]
def s00877 : List ℕ := [839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087]
def s00878 : List ℕ := [1093,1097,1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00879 : List ℕ := [1367,1373]
def s00880 : List ℕ := [593,599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839]
def s00881 : List ℕ := [853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097]
def s00882 : List ℕ := [1103,1109,1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00883 : List ℕ := []
def s00884 : List ℕ := [599,607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839]
def s00885 : List ℕ := [853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103]
def s00886 : List ℕ := [1109,1117,1129,1153,1163,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00887 : List ℕ := [607,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853]
def s00888 : List ℕ := [857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109]
def s00889 : List ℕ := [1117,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00890 : List ℕ := [617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863]
def s00891 : List ℕ := [877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117]
def s00892 : List ℕ := [1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307,1319]
def s00893 : List ℕ := [619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863]
def s00894 : List ℕ := [877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129]
def s00895 : List ℕ := [1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303,1307]
def s00896 : List ℕ := [643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863]
def s00897 : List ℕ := [877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129]
def s00898 : List ℕ := [1153,1163,1187,1193,1213,1217,1223,1229,1237,1249,1277,1279,1283,1289,1297,1303]
def s00899 : List ℕ := [653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887]
def s00900 : List ℕ := [907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153]
def s00901 : List ℕ := [1163,1187,1193,1213,1217,1223,1229,1237,1249]
def s00902 : List ℕ := [659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907]
def s00903 : List ℕ := [929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00904 : List ℕ := [1187,1193,1213,1217,1223,1229,1237,1249]
def s00905 : List ℕ := [673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907]
def s00906 : List ℕ := [929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00907 : List ℕ := [1187,1193,1213,1217,1223,1229,1237,1249]
def s00908 : List ℕ := [677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929]
def s00909 : List ℕ := [937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00910 : List ℕ := [1187,1193,1213,1217,1223,1229]
def s00911 : List ℕ := [683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929]
def s00912 : List ℕ := [937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187]
def s00913 : List ℕ := [1193,1213,1217,1223,1229]
def s00914 : List ℕ := [709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937]
def s00915 : List ℕ := [947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193]
def s00916 : List ℕ := [1213,1217,1223]
def s00917 : List ℕ := [719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947]
def s00918 : List ℕ := [967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187,1193]
def s00919 : List ℕ := [727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967]
def s00920 : List ℕ := [977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163,1187]
def s00921 : List ℕ := [733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983]
def s00922 : List ℕ := [997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00923 : List ℕ := [739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983]
def s00924 : List ℕ := [997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00925 : List ℕ := [743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983]
def s00926 : List ℕ := [997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00927 : List ℕ := [757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997]
def s00928 : List ℕ := [1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153,1163]
def s00929 : List ℕ := [769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013]
def s00930 : List ℕ := [1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129,1153]
def s00931 : List ℕ := [773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019]
def s00932 : List ℕ := [1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129]
def s00933 : List ℕ := [787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019]
def s00934 : List ℕ := [1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1129]
def s00935 : List ℕ := [797,809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039]
def s00936 : List ℕ := [1049,1063,1069,1087,1093,1097,1103,1109,1117,1129]
def s00937 : List ℕ := [809,823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049]
def s00938 : List ℕ := [1063,1069,1087,1093,1097,1103,1109,1117]
def s00939 : List ℕ := [823,827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063]
def s00940 : List ℕ := [1069,1087,1093,1097,1103,1109,1117]
def s00941 : List ℕ := [827,829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00942 : List ℕ := [1087,1093,1097,1103,1109]
def s00943 : List ℕ := [829,839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00944 : List ℕ := [1087,1093,1097,1103,1109]
def s00945 : List ℕ := [839,853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00946 : List ℕ := [1087,1093,1097,1103]
def s00947 : List ℕ := [853,857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093]
def s00948 : List ℕ := [1097]
def s00949 : List ℕ := [857,859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093]
def s00950 : List ℕ := [859,863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087]
def s00951 : List ℕ := [863,877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087]
def s00952 : List ℕ := [877,883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087]
def s00953 : List ℕ := [883,887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00954 : List ℕ := [887,907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00955 : List ℕ := [907,929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069]
def s00956 : List ℕ := [929,937,947,967,977,983,997,1009,1013,1019,1033,1039,1049,1063]
def s00957 : List ℕ := [937,947,967,977,983,997,1009,1013,1019,1033,1039,1049]
def s00958 : List ℕ := [947,967,977,983,997,1009,1013,1019,1033,1039,1049]
def s00959 : List ℕ := [967,977,983,997,1009,1013,1019,1033,1039,1049]
def s00960 : List ℕ := [977,983,997,1009,1013,1019,1033,1039]
def s00961 : List ℕ := [983,997,1009,1013,1019,1033]
def s00962 : List ℕ := [997,1009,1013,1019,1033]
def s00963 : List ℕ := [1009,1013,1019]
def s00964 : List ℕ := [1013,1019]
def s00965 : List ℕ := [1019]
def s00966 : List ℕ := []
def s00967 : List ℕ := [9227,9239,9257,9277,9283,9293,9319,9323,9337,9343,9377,9397,9403,9413,9419,9433,9437,9439,9467]
def s00968 : List ℕ := [9473,9479,9497,9533,9547,9587,9613,9619,9623,9629,9643,9649,9677,9679,9689,9697,9719]
def s00969 : List ℕ := [9733,9739,9743,9749,9769,9787,9803,9817,9829,9833,9839,9857,9859,9883,9887,9907,9923,9929,9949,9967,9973]
def s00970 : List ℕ := [10007,10009,10037,10039,10067,10069,10079,10093,10099,10103,10133,10139,10159,10163,10169,10177,10193]
def s00971 : List ℕ := [10243,10247,10253,10259,10267,10273,10289,10303,10313,10333,10343,10357,10369,10399,10427,10429,10433,10453,10457,10459,10463,10487]
def s00972 : List ℕ := [10499,10513,10529,10559,10567,10589,10597,10607,10613,10627,10639,10657,10663,10667,10687,10709,10723,10729,10733,10739]
def s00973 : List ℕ := [10753,10789,10799,10837,10847,10853,10859,10867,10883,10889,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003]
def s00974 : List ℕ := [11027,11047,11057,11069,11083,11087,11093,11113,11117,11119,11149,11159,11177,11197,11213,11239,11243,11257]
def s00975 : List ℕ := [11273,11279,11299,11317,11329,11353,11369,11383,11393,11399,11423,11437,11443,11467,11483,11489,11497,11503,11519]
def s00976 : List ℕ := [11527,11549,11579,11587,11593,11597,11617,11633,11657,11677,11689,11699,11717,11719]
def s00977 : List ℕ := [11777,11779,11783,11789,11807,11813,11827,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11939,11953,11959,11969,11987,12007]
def s00978 : List ℕ := [12037,12043,12049,12073,12097,12107,12109,12113,12119,12143,12149,12157,12163,12197,12203,12227,12239,12253,12263,12269,12277]
def s00979 : List ℕ := [12289,12323,12329,12343,12347,12373,12377,12379,12409,12413,12433,12437,12457,12473,12479,12487,12497,12517,12527,12539]
def s00980 : List ℕ := [12547,12553,12569,12577,12583,12589,12613,12619,12637,12647,12653,12659,12689,12697,12703,12713,12739,12743,12757,12763,12799]
def s00981 : List ℕ := [12809,12823,12829,12853,12889,12893,12899,12907,12917,12919,12923,12953,12967,12973,12979,12983,13003,13007,13009,13033,13037,13043,13049]
def s00982 : List ℕ := [13063,13093,13099,13103,13109,13127,13147,13159,13163,13177,13183,13217,13219,13229,13249,13259,13267,13297,13309]
def s00983 : List ℕ := [13313,13327,13337,13367,13397,13399,13417,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553]
def s00984 : List ℕ := [13577,13597,13613,13619,13627,13633,13649,13669,13679,13687,13693,13697,13709,13723,13729,13759,13763,13789,13799,13807]
def s00985 : List ℕ := [13829,13859,13873,13877,13879,13883,13903,13907,13913,13933,13963,13967,13997,13999,14009,14029,14033,14057]
def s00986 : List ℕ := [14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14243,14249,14293,14303,14323]
def s00987 : List ℕ := [14347,14369,14387,14389,14407,14419,14423,14437,14447,14449,14489,14503,14519,14533,14537,14543,14549,14557,14563]
def s00988 : List ℕ := [14627,14629,14633,14639,14653,14657,14683,14699,14713,14717,14723,14737,14747,14753,14759,14767,14779,14797,14813,14827,14843]
def s00989 : List ℕ := [14867,14869,14879,14887,14923,14929,14947,14957,14969,14983,15013,15017,15053,15073,15077,15083]
def s00990 : List ℕ := [15107,15137,15139,15149,15173,15187,15193,15199,15217,15227,15233,15259,15263,15269,15287,15289,15299,15307,15313,15319,15329,15349,15359]
def s00991 : List ℕ := [15373,15377,15383,15413,15427,15439,15443,15473,15493,15497,15527,15559,15569,15583,15607]
def s00992 : List ℕ := [15629,15643,15647,15649,15667,15679,15683,15727,15737,15739,15749,15767,15773,15787,15797,15803,15817,15823,15859]
def s00993 : List ℕ := [15877,15887,15889,15907,15913,15919,15937,15959,15973,16007,16033,16057,16063,16067,16069,16073,16087,16097,16127]
def s00994 : List ℕ := [16139,16183,16187,16193,16217,16223,16229,16249,16253,16267,16273,16319,16333,16339,16349,16363,16369]
def s00995 : List ℕ := [16427,16433,16447,16453,16477,16487,16519,16529,16547,16553,16567,16573,16603,16619,16633]
def s00996 : List ℕ := [16649,16657,16673,16693,16699,16703,16729,16747,16763,16787,16823,16829,16843,16883,16889]
def s00997 : List ℕ := [16903,16927,16937,16943,16963,16979,16993,17027,17029,17033,17047,17053,17077,17093,17099,17107,17117,17123,17137]
def s00998 : List ℕ := [17159,17167,17183,17189,17203,17207,17209,17239,17257,17293,17299,17317,17327,17333,17359,17377,17383,17387,17389,17393]
def s00999 : List ℕ := [17417,17419,17449,17467,17477,17483,17489,17497,17509,17539,17569,17573,17579,17597,17599,17609,17623,17627,17657,17659]
def s01000 : List ℕ := [17669,17683,17707,17713,17729,17737,17749,17783,17789,17807,17827,17837,17839,17863,17903,17909]
def s01001 : List ℕ := [17923,17929,17939,17957,17959,17977,17987,17989,18047,18049,18059,18077,18097,18119,18133,18143,18149,18169]
def s01002 : List ℕ := [18199,18217,18223,18229,18233,18253,18257,18269,18287,18289,18307,18313,18329,18353,18367,18379,18397,18413,18427]
def s01003 : List ℕ := [18433,18439,18443,18457,18493,18503,18517,18523,18539,18553,18587,18593,18617,18637,18679]
def s01004 : List ℕ := [18713,18719,18743,18749,18757,18787,18793,18797,18803,18839,18859,18869,18899,18913,18917,18919]
def s01005 : List ℕ := [18947,18959,18973,18979,19009,19037,19069,19073,19079,19087,19139,19157,19163,19183]
def s01006 : List ℕ := [19213,19219,19237,19249,19259,19273,19289,19309,19319,19333,19373,19379,19387,19403,19417,19423,19427,19429,19433,19447]
def s01007 : List ℕ := [19463,19469,19477,19483,19489,19507,19543,19553,19559,19577,19583,19597,19603,19687,19697,19699,19709]
def s01008 : List ℕ := [19717,19727,19739,19753,19759,19763,19777,19793,19813,19819,19843,19853,19867,19889,19919,19927,19937,19949,19963]
def s01009 : List ℕ := [19973,19979,19993,19997,20023,20029,20047,20063,20089,20107,20113,20117,20123,20129,20143,20147,20149,20173,20183,20219]
def s01010 : List ℕ := [20233,20249,20269,20287,20297,20323,20327,20333,20347,20353,20357,20359,20389,20393,20399,20443,20477,20479]
def s01011 : List ℕ := [20507,20509,20533,20543,20549,20563,20593,20599,20627,20639,20663,20693,20707,20717,20719]
def s01012 : List ℕ := [20743,20747,20753,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20929,20947,20959,20963,20983]
def s01013 : List ℕ := [21013,21017,21019,21023,21059,21067,21089,21107,21139,21143,21149,21157,21163,21169,21179,21187,21193,21227,21247]
def s01014 : List ℕ := [21269,21277,21283,21313,21317,21323,21347,21377,21379,21383,21397,21407,21419,21467,21487,21493,21499,21503]
def s01015 : List ℕ := [21517,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21613,21617,21647,21649,21673,21683,21713,21727,21739,21757]
def s01016 : List ℕ := [21767,21773,21787,21799,21803,21817,21839,21859,21863,21893,21929,21937,21943,21977,21997,22013]
def s01017 : List ℕ := [22027,22037,22039,22063,22067,22073,22093,22109,22123,22129,22133,22147,22153,22157,22159,22189,22229,22247,22259]
def s01018 : List ℕ := [22273,22277,22279,22283,22303,22343,22349,22367,22369,22397,22409,22433,22447,22453,22469,22483]
def s01019 : List ℕ := [22543,22549,22567,22613,22619,22637,22639,22643,22669,22679,22697,22709,22717,22727,22739,22769,22777,22783]
def s01020 : List ℕ := [22787,22807,22817,22853,22859,22907,22937,22943,22963,22973,22993,23003,23017,23027,23039]
def s01021 : List ℕ := [23053,23057,23059,23063,23099,23117,23159,23167,23173,23189,23197,23203,23209,23227,23269,23279,23293]
def s01022 : List ℕ := [23297,23327,23339,23357,23369,23399,23417,23459,23473,23497,23509,23537,23539,23549]
def s01023 : List ℕ := [23557,23563,23567,23593,23603,23609,23623,23627,23629,23633,23663,23677,23687,23689,23719,23743,23747,23753,23767,23773]
def s01024 : List ℕ := [23813,23819,23833,23857,23869,23873,23879,23887,23893,23899,23909,23917,23929,23957,23977,23993,24007,24019,24023,24029,24043,24049]
def s01025 : List ℕ := [24077,24083,24097,24103,24107,24109,24113,24133,24137,24179,24197,24203,24223,24229,24239,24247,24317]
def s01026 : List ℕ := [24329,24337,24373,24379,24407,24413,24419,24439,24443,24469,24499,24509,24517,24527,24533,24547]
def s01027 : List ℕ := [24593,24623,24659,24677,24683,24697,24709,24733,24749,24763,24767,24793,24799,24809]
def s01028 : List ℕ := [24847,24859,24877,24889,24907,24917,24919,24923,24943,24953,24977,24979,24989,25013,25033,25037,25057,25073,25087]
def s01029 : List ℕ := [25097,25117,25127,25147,25153,25163,25169,25183,25189,25219,25229,25237,25243,25247,25253,25303,25307,25339,25343]
def s01030 : List ℕ := [25349,25357,25367,25373,25409,25439,25447,25453,25457,25463,25469,25523,25577,25579,25583,25589]
def s01031 : List ℕ := [25603,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25747,25759,25763,25793,25799,25819,25847,25849]
def s01032 : List ℕ := [25867,25873,25889,25903,25913,25919,25933,25939,25943,25969,25999,26003,26017,26029,26053,26083,26099]
def s01033 : List ℕ := [26113,26119,26153,26177,26189,26203,26209,26227,26237,26249,26263,26267,26293,26309,26317,26339,26347,26357]
def s01034 : List ℕ := [26387,26393,26399,26407,26417,26423,26437,26459,26479,26489,26497,26513,26539,26557,26573,26597]
def s01035 : List ℕ := [26627,26633,26647,26669,26683,26687,26693,26699,26713,26717,26723,26729,26737,26759,26777,26783,26813,26833,26839,26849,26863,26879]
def s01036 : List ℕ := [26893,26903,26927,26947,26953,26959,26987,26993,27017,27043,27059,27067,27073,27077,27103,27107,27109,27127]
def s01037 : List ℕ := [27143,27179,27197,27239,27253,27259,27277,27283,27299,27329,27337,27367]
def s01038 : List ℕ := [27397,27407,27409,27427,27449,27457,27479,27487,27509,27527,27529,27539,27583,27617]
def s01039 : List ℕ := [1399,1409,1423,1427,1429,1433,1439,1447,1453,1459,1487,1489,1493,1499,1523,1543,1549,1553,1567,1579,1583,1607,1609,1613,1619,1627,1637]
def s01040 : List ℕ := [1657,1663,1667,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1789,1823,1847,1867,1873,1877,1879,1889,1907]
def s01041 : List ℕ := [1913,1933,1949,1973,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2063,2069,2083,2087,2089,2099,2113,2137,2143,2153]
def s01042 : List ℕ := [2179,2203,2207,2213,2237,2239,2269,2273,2287,2293,2297,2309,2333,2339,2347,2377,2383,2389,2393,2399,2417]
def s01043 : List ℕ := [2423,2437,2447,2459,2467,2477,2503,2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677]
def s01044 : List ℕ := [2683,2687,2689,2693,2707,2713,2719,2729,2749,2753,2767,2777,2789,2797,2803,2819,2833,2837,2843,2857,2879,2887,2897,2903,2909,2917]
def s01045 : List ℕ := [2939,2953,2957,2963,2969,2999,3019,3023,3037,3049,3067,3083,3089,3109,3119,3137,3163,3167,3169,3187]
def s01046 : List ℕ := [3203,3209,3217,3229,3253,3257,3259,3299,3313,3319,3323,3329,3343,3347,3359,3373,3389,3407,3413,3433]
def s01047 : List ℕ := [3449,3457,3463,3467,3469,3499,3517,3527,3529,3533,3539,3547,3557,3559,3583,3593,3607,3613,3617,3623,3637,3643,3659,3673,3677,3697]
def s01048 : List ℕ := [3719,3727,3733,3739,3767,3769,3779,3793,3797,3803,3823,3833,3847,3853,3863,3889,3907,3917,3919,3923,3929,3943,3947]
def s01049 : List ℕ := [3967,3989,4003,4007,4013,4019,4027,4049,4057,4073,4079,4093,4099,4127,4129,4133,4139,4153,4157,4159,4177]
def s01050 : List ℕ := [929,937,947,953,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1109,1117,1123,1129,1153,1163]
def s01051 : List ℕ := [1187,1193,1213,1223,1229,1237,1249,1259,1277,1279,1283,1289,1297,1303,1307,1319,1327,1367,1373,1399,1409,1423,1427,1429,1433]
def s01052 : List ℕ := [1439,1447,1453,1459,1487,1489,1493,1523,1543,1549,1553,1567,1579,1583,1607,1609,1613,1619,1627,1637,1657,1663,1667,1669,1693]
def s01053 : List ℕ := [1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949]
def s01054 : List ℕ := [1973,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2063,2069,2083,2087,2089,2099,2113,2137,2143,2153,2179,2203]
def s01055 : List ℕ := [2207,2213,2237,2239,2267,2269,2273,2287,2293,2297,2309,2333,2339,2347,2377,2383,2389,2393,2399,2417,2423,2437,2447,2459]
def s01056 : List ℕ := [2467,2473,2477,2503,2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677,2683,2687,2689,2693,2707,2713]
def s01057 : List ℕ := [2719,2729,2749,2753,2767]
def s01058 : List ℕ := [809,823,827,829,839,853,857,859,863,877,883,887,907,919,929,937,947,953,967,977,983,997,1009,1013,1019,1033,1039,1049]
def s01059 : List ℕ := [1063,1069,1087,1093,1097,1109,1117,1123,1129,1153,1163,1187,1193,1213,1223,1229,1237,1249,1259,1277,1279,1283,1289,1297,1303,1307]
def s01060 : List ℕ := [1319,1327,1367,1373,1399,1409,1423,1427,1429,1433,1439,1447,1453,1459,1487,1489,1493,1499,1523,1543,1549,1553]
def s01061 : List ℕ := [1567,1579,1583,1607,1609,1613,1619,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1789]
def s01062 : List ℕ := [1823,1847,1867,1873,1877,1879,1889,1907,1913,1933,1949,1973,1979,1987,1993,1997,1999,2003,2017,2027,2029,2039,2063,2069]
def s01063 : List ℕ := [2083,2087,2089,2099,2113,2137,2143,2153,2179,2203,2207,2213,2237,2239,2267,2269,2273,2287,2293,2297,2309,2333]
def s01064 : List ℕ := [2339,2347,2377,2383,2389]
def s01065 : List ℕ := [643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887]
def s01066 : List ℕ := [907,919,929,937,947,953,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1109,1117,1123,1129]
def s01067 : List ℕ := [1153,1163,1187,1193,1213,1223,1229,1237,1249,1259,1277,1279,1283,1289,1297,1303,1307,1319,1327,1367,1373,1399]
def s01068 : List ℕ := [1409,1423,1427,1429,1433,1439,1447,1453,1459,1487,1489,1493,1499,1523,1543,1549,1553,1567,1579,1607,1609,1613,1619,1627,1637]
def s01069 : List ℕ := [1657,1663,1667,1669,1693,1697,1699,1709,1723,1733,1747,1753,1759,1777,1783,1789,1823,1847,1867,1873,1877,1879,1889]
def s01070 : List ℕ := [397,409,433,439,443,449,463,467,479,487,499,503,523,547,557,563,569,577,587,593,599,607,613,617,619,643]
def s01071 : List ℕ := [653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887]
def s01072 : List ℕ := [907,919,929,937,947,953,967,977,983,997,1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1109,1117,1123,1129,1153]
def s01073 : List ℕ := [1163]
def s01074 : List ℕ := [337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479,487,499,503,509,523,547,557,563,569]
def s01075 : List ℕ := [577,587,593,599,607,613,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809,827,829]
def s01076 : List ℕ := [839,853,857,859,863,877,883,887,907,919,929,937,947,953]
def s01077 : List ℕ := [313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479,487,499,503,509,523,547,563]
def s01078 : List ℕ := [569,577,587,593,599,607,613,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773,787,797,809]
def s01079 : List ℕ := [823,827,829,839,853,857,859,863,877,883,887,907,919]
def s01080 : List ℕ := [269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479,487,499,503,509,523]
def s01081 : List ℕ := [547,557,563,569,577,587,593,599,607,613,617,619,643,653,659,673,677,683,709,719,727,733,739,743,757,769,773]
def s01082 : List ℕ := [787,797]
def s01083 : List ℕ := [257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479,487,499]
def s01084 : List ℕ := [503,509,523,547,557,563,569,577,587,593,599,607,613,617,619,643,653,659,673,677,683,709,719,727,733]
def s01085 : List ℕ := [233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479,487]
def s01086 : List ℕ := [499,503,509,523,547,557,563,569,577,587,593,599,607,613,617,619,643,659,673,677,683]
def s01087 : List ℕ := [227,233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479]
def s01088 : List ℕ := [487,499,503,509,523,547,557,563,569,577,587,593,599,607,613,617,619,643,653,659]
def s01089 : List ℕ := [223,227,233,239,257,263,269,277,283,293,307,313,317,337,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467]
def s01090 : List ℕ := [479,487,499,503,509,523,547,557,563,569,577,587,593,599,607,613,617,619]
def s01091 : List ℕ := [223,227,233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,367,373,379,383,389,397,409,433,439,443,449]
def s01092 : List ℕ := [463,467,479,487,499,503,509,523,547,557,563,569,577,587,593,599,607,613]
def s01093 : List ℕ := [197,199,223,227,233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449]
def s01094 : List ℕ := [463,467,479,487,499,503,509,523,547,557,563]
def s01095 : List ℕ := [199,223,227,233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449]
def s01096 : List ℕ := [463,467,479,487,499,503,509,523,547,557]
def s01097 : List ℕ := [223,227,233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449]
def s01098 : List ℕ := [463,467,479,487,499,503,509,523,547]
def s01099 : List ℕ := [227,233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479]
def s01100 : List ℕ := [487,499]
def s01101 : List ℕ := [233,239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467,479]
def s01102 : List ℕ := [487]
def s01103 : List ℕ := [239,257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,479]
def s01104 : List ℕ := [257,263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449,463,467]
def s01105 : List ℕ := [263,269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449]
def s01106 : List ℕ := [269,277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443,449]
def s01107 : List ℕ := [277,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433,439,443]
def s01108 : List ℕ := [283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,433]
def s01109 : List ℕ := [293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409]
def s01110 : List ℕ := [307,313,317,337,347,349,353,359,367,373,379,383,389,397,409]
def s01111 : List ℕ := [313,317,337,347,349,353,359,367,373,379,383,389,397,409]
def s01112 : List ℕ := [317,337,347,349,353,359,367,373,379,383,389,397,409]
def s01113 : List ℕ := [337,347,349,353,359,367,373,379,383,389,397,409]
def s01114 : List ℕ := [347,349,353,359,367,373,379,383,389,397]
def s01115 : List ℕ := [349,353,359,367,373,379,383,389]
def s01116 : List ℕ := [353,359,367,373,379,383,389]
def s01117 : List ℕ := [359,367,373,379,383,389]
def s01118 : List ℕ := [367,373,379,383,389]
def s01119 : List ℕ := [373,379,383]
def s01120 : List ℕ := [379,383]
def s01121 : List ℕ := [383]
def s01122 : List ℕ := [977,983,997,1009,1019,1033,1039,1049,1063,1069,1087,1093,1097,1103,1109,1117,1123,1129,1153,1163,1187,1193,1213,1217]
def s01123 : List ℕ := [1223,1229,1237,1249,1259,1277,1279,1283,1297,1303,1307,1319,1327,1367,1373,1399,1409,1423,1429,1433,1439,1447,1453,1459]
def s01124 : List ℕ := [1483,1487,1489,1493,1499,1523,1543,1549,1553,1559,1567,1579,1583,1597,1607,1609,1613,1619,1627,1637,1663,1667,1669,1693,1699,1709,1723]
def s01125 : List ℕ := [1733,1747,1753,1759,1777,1783,1787,1789,1823,1847,1867,1873,1877,1879,1889,1907,1913,1949,1973,1987]
def s01126 : List ℕ := [1993,1997,1999,2003,2017,2027,2029,2039,2053,2063,2069,2083,2087,2089,2099,2113,2129,2137,2143,2153,2179,2203,2207,2213,2237,2239,2243]
def s01127 : List ℕ := [2267,2269,2273,2287,2293,2297,2309,2339,2357,2377,2383,2389,2399,2417,2423,2437,2447,2459,2467,2473,2477]
def s01128 : List ℕ := [2503,2539,2543,2549,2557,2579,2593,2609,2617,2633,2647,2657,2659,2663,2677,2683,2687,2689,2693,2699,2707,2713,2719,2729,2749,2753]
def s01129 : List ℕ := [2767,2777,2789,2797,2803,2819,2833,2837,2843,2857,2879,2887]
def s01130 : List ℕ := [337,347,349,353,359,367,373,379,383,389,397,409,419,433,439,443,449,457,463,467,479,487,499,503,509,523,547,557,563,569,577,587]
def s01131 : List ℕ := [593,607,613,617,619,643,647,653,659,673,677,683,719,727,733,739,743,757,769,773,787,797,809,823,839]
def s01132 : List ℕ := [853,857,859,863,877,883,887,907,919,929,937,947,953,977,983,997]
def s01133 : List ℕ := [199,223,227,229,233,239,257,263,283,293,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409,419,433,439,443,449]
def s01134 : List ℕ := [457,463,467,479,487,499,503,509,523,547,557,563,569,577,587,593]
def s01135 : List ℕ := [163,167,173,179,193,197,199,223,227,229,233,239,257,263,269,283,307,313,317,337,347,349,353,359,367,373,379,383,389,397,409]
def s01136 : List ℕ := [419,433,443,449,457,463,467]
def s01137 : List ℕ := [137,149,157,163,167,173,179,193,197,199,223,227,229,233,239,257,263,269,283,293,307,313,337,347,349,353,359,367,373,379,383,389]
def s01138 : List ℕ := [397]
def s01139 : List ℕ := [127,137,149,157,163,173,179,193,197,199,223,227,229,233,239,257,263,269,283,293,307,313,317,337,347,349,353,359,367,373]
def s01140 : List ℕ := [127,137,149,157,163,167,173,193,197,199,223,227,229,233,239,257,263,269,283,293,307,313,317,337]
def s01141 : List ℕ := [107,109,113,127,137,149,157,163,167,173,179,193,197,199,223,227,229,233,239,257,263,269,283,293,307]
def s01142 : List ℕ := [107,109,113,127,137,149,157,163,167,173,179,193,197,199,223,227,229,233,239,257,263,269,283]
def s01143 : List ℕ := [109,113,127,137,149,157,163,167,173,179,193,197,199,223,227,229,233,239,257,263,269]
def s01144 : List ℕ := [113,127,137,149,157,163,167,173,179,193,197,199,223,227,229,233,239,257,263,269]
def s01145 : List ℕ := [127,137,149,157,163,167,173,179,193,197,199,223,229,233,239,257,263]
def s01146 : List ℕ := [137,149,157,163,167,173,179,193,197,199,223,227,229,233,239]
def s01147 : List ℕ := [149,157,163,167,173,179,193,197,199,223,227,229,233]
def s01148 : List ℕ := [157,163,167,173,179,193,197,199,223]
def s01149 : List ℕ := [163,167,173,179,193,197,199]
def s01150 : List ℕ := [167,173,179,193,197,199]
def s01151 : List ℕ := [173,179,193,197,199]
def s01152 : List ℕ := [179,193,197,199]
def s01153 : List ℕ := [193,197,199]
def s01154 : List ℕ := [197,199]
def s01155 : List ℕ := [199]
def s01156 : List ℕ := []
def s01157 : List ℕ := [499,503,509,547,557,563,569,577,587,599,607,613,617,619,643,647,653,659,673,677,683,709,719,727,733,739,743]
def s01158 : List ℕ := [757,769,773,787,797,809,823,827,829,839,853,857,859,863,877,883,887,907,919,937,947,953,967,977,983,997]
def s01159 : List ℕ := [1009,1013,1019,1033,1039,1049,1063,1069,1087,1093,1097,1109,1117,1123,1129,1153,1163,1187,1193,1213,1217,1223,1229,1237,1249]
def s01160 : List ℕ := [1279,1283,1289,1297,1303,1307,1319,1327,1367,1373,1399,1409,1423,1427,1429,1433,1439,1447,1453,1459]
def s01161 : List ℕ := [179,193,197,199,223,227,229,239,257,263,269,277,283,293,307,313,317,337,347,353,359,367,373,379,383,389,397,409,419]
def s01162 : List ℕ := [433,439,443,449,457,463,467,479,487,499,503]
def s01163 : List ℕ := [127,137,139,149,157,163,167,173,179,193,197,199,223,227,229,239,257,263,269,277,293,307,313,317,337,347,353,359,367,373]
def s01164 : List ℕ := [97,103,109,113,127,137,139,149,157,163,167,173,179,193,197,199,223,227,229,239,257,263,269,277,283]
def s01165 : List ℕ := [73,79,83,89,97,103,107,109,113,127,137,139,149,157,163,167,173,179,193,197,199]
def s01166 : List ℕ := [79,83,89,97,103,107,109,113,127,137,139,149,157,163,167,173,179]
def s01167 : List ℕ := [83,89,97,103,107,109,113,127,137,139,149,157,163,167,173,179]
def s01168 : List ℕ := [89,97,103,107,109,113,127,137,139,149,157,163,173]
def s01169 : List ℕ := [97,103,107,109,113,127,137,139,149,157,163]
def s01170 : List ℕ := [103,107,109,113,127,137,139,149,157]
def s01171 : List ℕ := [107,109,113,127,137,139,149]
def s01172 : List ℕ := [109,113,127,137,139,149]
def s01173 : List ℕ := [113,127,137,139]
def s01174 : List ℕ := [127,137,139]
def s01175 : List ℕ := [137,139]
def s01176 : List ℕ := [79,83,89,97,103,107,109,113,127,137,139,157,163,167,179,193,197,199]
def s01177 : List ℕ := [67,73,79,83,89,97,103,107,109,113,127,137,139,157,163,167,173,179]
def s01178 : List ℕ := [59,67,73,79,83,89,97,103,109,113,127,137,139,157,163]
def s01179 : List ℕ := [67,73,79,83,89,97,103,107,109,113,127,137,139]
def s01180 : List ℕ := [73,79,83,89,97,103,107,109,113,127]
def s01181 : List ℕ := [79,83,89,97,103,107,109,113,127]
def s01182 : List ℕ := [83,89,97,103,107,109,113]
def s01183 : List ℕ := [89,97,103,107,109,113]
def s01184 : List ℕ := [97,103,107,109,113]
def s01185 : List ℕ := [103,107,109]
def s01186 : List ℕ := [107,109]
def s01187 : List ℕ := []
def s01188 : List ℕ := [53,59,67,73,79,83,89,97,103,107,109,113,127,137,139,149]
def s01189 : List ℕ := [59,67,73,79,83,89,97,103,109,113,127]
def s01190 : List ℕ := [67,73,79,83,89,97,103,107,109,113]
def s01191 : List ℕ := [73,79,83,89,97,103,107,109,113]
def s01192 : List ℕ := [79,83,89,97,103,107,109]
def s01193 : List ℕ := [83,89,97,103]
def s01194 : List ℕ := [89,97,103]
def s01195 : List ℕ := [97]
def s01196 : List ℕ := []
def s01197 : List ℕ := [59,67,73,79,83,89,97,103,109,113]
def s01198 : List ℕ := [67,73,79,83,89,97,103,107,109,113]
def s01199 : List ℕ := [73,79,83,89,97,103,107]
def s01200 : List ℕ := [79,83,89,97]
def s01201 : List ℕ := [83,89,97]
def s01202 : List ℕ := [89,97]
def s01203 : List ℕ := []
def s01204 : List ℕ := [67,73,79,83,89,97,103]
def s01205 : List ℕ := [73,79,83,89,97]
def s01206 : List ℕ := [79,83,89]
def s01207 : List ℕ := [83,89]
def s01208 : List ℕ := [89]
def s01209 : List ℕ := [73,79,83,89]
def s01210 : List ℕ := [79,83,89]
def s01211 : List ℕ := [83]
def s01212 : List ℕ := []
def s01213 : List ℕ := [79,83]
def s01214 : List ℕ := []
def s01215 : List ℕ := []
def s01216 : List ℕ := [191,193,223,227,229,233,241,251,257,263,269,271,277,283,293,307,313,317,347,349,359,367,383,389,401,409,431,433,439]
def s01217 : List ℕ := [443,457,461,467,479,487,499,503,509,521,523,541]
def s01218 : List ℕ := [97,101,103,107,109,131,137,139,151,157,163,167,173,179,181,191,193,227,229,233,241,251,257,263,269,271,277]
def s01219 : List ℕ := [79,97,101,103,107,109,131,137,139,149,151,157,163,167,173,179,181,191,193]
def s01220 : List ℕ := [61,73,79,83,97,101,103,107,109,131,137,139,149,151,157,163,167,173,179]
def s01221 : List ℕ := [59,61,73,79,83,97,101,103,109,131,137,139,149,151]
def s01222 : List ℕ := [61,73,79,83,97,101,103,107,109,131,137,139]
def s01223 : List ℕ := [73,79,83,97,101,103,107,109,131,137]
def s01224 : List ℕ := [79,83,97,101,103,107,109]
def s01225 : List ℕ := [83,97,101,103,107,109]
def s01226 : List ℕ := [97,101,103,107,109]
def s01227 : List ℕ := [101,103,107]
def s01228 : List ℕ := [103]
def s01229 : List ℕ := []
def s01230 : List ℕ := [137,149,151,163,167,173,179,181,191,193,199,223,227,229,233,241,251,257,263,269,271,283,293,307,311,317,331]
def s01231 : List ℕ := [59,61,67,73,83,89,97,101,103,107,109,137,139]
def s01232 : List ℕ := [41,47,59,61,67,73,83,89,97,101,103,107,109]
def s01233 : List ℕ := [47,59,61,67,73,89,97,101,103]
def s01234 : List ℕ := [59,61,67,73,83,89]
def s01235 : List ℕ := [61,67,73]
def s01236 : List ℕ := [67,73]
def s01237 : List ℕ := [73]
def s01238 : List ℕ := []
def s01239 : List ℕ := [59,61,67,73,79,83,89,97,101,107,109,131,139,149,151,157]
def s01240 : List ℕ := [37,41,53,59,61,67,73,79,83,89,97,101]
def s01241 : List ℕ := [37,41,47,53,59,61,67,73]
def s01242 : List ℕ := [41,47,53,59,61]
def s01243 : List ℕ := [47,53,59,61]
def s01244 : List ℕ := [53]
def s01245 : List ℕ := []
def s01246 : List ℕ := [31,37,41,53,59,61,67,73,79,83]
def s01247 : List ℕ := [37,41,47,53,59,61]
def s01248 : List ℕ := [41,47,53]
def s01249 : List ℕ := [47,53]
def s01250 : List ℕ := []
def s01251 : List ℕ := [37,41,53]
def s01252 : List ℕ := [41]
def s01253 : List ℕ := []
def s01254 : List ℕ := [41]
def s01255 : List ℕ := [29,31,37,41,43,47]
def s01256 : List ℕ := [29,31,37,41,43,47]
def s01257 : List ℕ := [31,37]
def s01258 : List ℕ := [37]
def s01259 : List ℕ := [29,31,37]
def s01260 : List ℕ := [31]
def s01261 : List ℕ := []
def s01262 : List ℕ := [23,29,31]
def s01263 : List ℕ := [29]
def s01264 : List ℕ := []
def s01265 : List ℕ := []

end OddPerfectResearch.PrimitiveRadical.SevenPrefixNumbers

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00000 : slice 5 17 257 65537 65793 = SevenPrefixNumbers.s00000 := by decide +kernel
theorem e00001 : slice 5 17 257 65793 66049 = SevenPrefixNumbers.s00001 := by decide +kernel
theorem e00002 : slice 5 17 257 66049 66305 = SevenPrefixNumbers.s00002 := by decide +kernel
theorem e00003 : slice 5 17 257 66305 66561 = SevenPrefixNumbers.s00003 := by decide +kernel
theorem e00004 : slice 5 17 257 66561 66817 = SevenPrefixNumbers.s00004 := by decide +kernel
theorem e00005 : slice 5 17 257 66817 67073 = SevenPrefixNumbers.s00005 := by decide +kernel
theorem e00006 : slice 5 17 257 67073 67329 = SevenPrefixNumbers.s00006 := by decide +kernel
theorem e00007 : slice 5 17 257 67329 67585 = SevenPrefixNumbers.s00007 := by decide +kernel
theorem e00008 : slice 5 17 257 67585 67841 = SevenPrefixNumbers.s00008 := by decide +kernel
theorem e00009 : slice 5 17 257 67841 68097 = SevenPrefixNumbers.s00009 := by decide +kernel
theorem e00010 : slice 5 17 257 68097 68353 = SevenPrefixNumbers.s00010 := by decide +kernel
theorem e00011 : slice 5 17 257 68353 68609 = SevenPrefixNumbers.s00011 := by decide +kernel
theorem e00012 : slice 5 17 257 68609 68865 = SevenPrefixNumbers.s00012 := by decide +kernel
theorem e00013 : slice 5 17 257 68865 69121 = SevenPrefixNumbers.s00013 := by decide +kernel
theorem e00014 : slice 5 17 257 69121 69377 = SevenPrefixNumbers.s00014 := by decide +kernel
theorem e00015 : slice 5 17 257 69377 69633 = SevenPrefixNumbers.s00015 := by decide +kernel
theorem e00016 : slice 5 17 257 69633 69889 = SevenPrefixNumbers.s00016 := by decide +kernel
theorem e00017 : slice 5 17 257 69889 70145 = SevenPrefixNumbers.s00017 := by decide +kernel
theorem e00018 : slice 5 17 257 70145 70401 = SevenPrefixNumbers.s00018 := by decide +kernel
theorem e00019 : slice 5 17 257 70401 70657 = SevenPrefixNumbers.s00019 := by decide +kernel
theorem e00020 : slice 5 17 257 70657 70913 = SevenPrefixNumbers.s00020 := by decide +kernel
theorem e00021 : slice 5 17 257 70913 71169 = SevenPrefixNumbers.s00021 := by decide +kernel
theorem e00022 : slice 5 17 257 71169 71425 = SevenPrefixNumbers.s00022 := by decide +kernel
theorem e00023 : slice 5 17 257 71425 71681 = SevenPrefixNumbers.s00023 := by decide +kernel
theorem e00024 : slice 5 17 257 71681 71937 = SevenPrefixNumbers.s00024 := by decide +kernel
theorem e00025 : slice 5 17 257 71937 72193 = SevenPrefixNumbers.s00025 := by decide +kernel
theorem e00026 : slice 5 17 257 72193 72449 = SevenPrefixNumbers.s00026 := by decide +kernel
theorem e00027 : slice 5 17 257 72449 72705 = SevenPrefixNumbers.s00027 := by decide +kernel
theorem e00028 : slice 5 17 257 72705 72961 = SevenPrefixNumbers.s00028 := by decide +kernel
theorem e00029 : slice 5 17 257 72961 73217 = SevenPrefixNumbers.s00029 := by decide +kernel
theorem e00030 : slice 5 17 257 73217 73473 = SevenPrefixNumbers.s00030 := by decide +kernel
theorem e00031 : slice 5 17 257 73473 73729 = SevenPrefixNumbers.s00031 := by decide +kernel
theorem e00032 : slice 5 17 257 73729 73985 = SevenPrefixNumbers.s00032 := by decide +kernel
theorem e00033 : slice 5 17 257 73985 74241 = SevenPrefixNumbers.s00033 := by decide +kernel
theorem e00034 : slice 5 17 257 74241 74497 = SevenPrefixNumbers.s00034 := by decide +kernel
theorem e00035 : slice 5 17 257 74497 74753 = SevenPrefixNumbers.s00035 := by decide +kernel
theorem e00036 : slice 5 17 257 74753 75009 = SevenPrefixNumbers.s00036 := by decide +kernel
theorem e00037 : slice 5 17 257 75009 75265 = SevenPrefixNumbers.s00037 := by decide +kernel
theorem e00038 : slice 5 17 257 75265 75521 = SevenPrefixNumbers.s00038 := by decide +kernel
theorem e00039 : slice 5 17 257 75521 75777 = SevenPrefixNumbers.s00039 := by decide +kernel
theorem e00040 : slice 5 17 257 75777 76033 = SevenPrefixNumbers.s00040 := by decide +kernel
theorem e00041 : slice 5 17 257 76033 76289 = SevenPrefixNumbers.s00041 := by decide +kernel
theorem e00042 : slice 5 17 257 76289 76545 = SevenPrefixNumbers.s00042 := by decide +kernel
theorem e00043 : slice 5 17 257 76545 76801 = SevenPrefixNumbers.s00043 := by decide +kernel
theorem e00044 : slice 5 17 257 76801 77057 = SevenPrefixNumbers.s00044 := by decide +kernel
theorem e00045 : slice 5 17 257 77057 77313 = SevenPrefixNumbers.s00045 := by decide +kernel
theorem e00046 : slice 5 17 257 77313 77569 = SevenPrefixNumbers.s00046 := by decide +kernel
theorem e00047 : slice 5 17 257 77569 77825 = SevenPrefixNumbers.s00047 := by decide +kernel
theorem e00048 : slice 5 17 257 77825 78081 = SevenPrefixNumbers.s00048 := by decide +kernel
theorem e00049 : slice 5 17 257 78081 78337 = SevenPrefixNumbers.s00049 := by decide +kernel
theorem e00050 : slice 5 17 257 78337 78593 = SevenPrefixNumbers.s00050 := by decide +kernel
theorem e00051 : slice 5 17 257 78593 78849 = SevenPrefixNumbers.s00051 := by decide +kernel
theorem e00052 : slice 5 17 257 78849 79105 = SevenPrefixNumbers.s00052 := by decide +kernel
theorem e00053 : slice 5 17 257 79105 79361 = SevenPrefixNumbers.s00053 := by decide +kernel
theorem e00054 : slice 5 17 257 79361 79617 = SevenPrefixNumbers.s00054 := by decide +kernel
theorem e00055 : slice 5 17 257 79617 79873 = SevenPrefixNumbers.s00055 := by decide +kernel
theorem e00056 : slice 5 17 257 79873 80129 = SevenPrefixNumbers.s00056 := by decide +kernel
theorem e00057 : slice 5 17 257 80129 80385 = SevenPrefixNumbers.s00057 := by decide +kernel
theorem e00058 : slice 5 17 257 80385 80641 = SevenPrefixNumbers.s00058 := by decide +kernel
theorem e00059 : slice 5 17 257 80641 80897 = SevenPrefixNumbers.s00059 := by decide +kernel
theorem e00060 : slice 5 17 257 80897 81153 = SevenPrefixNumbers.s00060 := by decide +kernel
theorem e00061 : slice 5 17 257 81153 81409 = SevenPrefixNumbers.s00061 := by decide +kernel
theorem e00062 : slice 5 17 257 81409 81665 = SevenPrefixNumbers.s00062 := by decide +kernel
theorem e00063 : slice 5 17 257 81665 81921 = SevenPrefixNumbers.s00063 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00064 : slice 5 17 257 81921 82177 = SevenPrefixNumbers.s00064 := by decide +kernel
theorem e00065 : slice 5 17 257 82177 82433 = SevenPrefixNumbers.s00065 := by decide +kernel
theorem e00066 : slice 5 17 257 82433 82689 = SevenPrefixNumbers.s00066 := by decide +kernel
theorem e00067 : slice 5 17 257 82689 82945 = SevenPrefixNumbers.s00067 := by decide +kernel
theorem e00068 : slice 5 17 257 82945 83201 = SevenPrefixNumbers.s00068 := by decide +kernel
theorem e00069 : slice 5 17 257 83201 83457 = SevenPrefixNumbers.s00069 := by decide +kernel
theorem e00070 : slice 5 17 257 83457 83713 = SevenPrefixNumbers.s00070 := by decide +kernel
theorem e00071 : slice 5 17 257 83713 83969 = SevenPrefixNumbers.s00071 := by decide +kernel
theorem e00072 : slice 5 17 257 83969 84225 = SevenPrefixNumbers.s00072 := by decide +kernel
theorem e00073 : slice 5 17 257 84225 84481 = SevenPrefixNumbers.s00073 := by decide +kernel
theorem e00074 : slice 5 17 257 84481 84737 = SevenPrefixNumbers.s00074 := by decide +kernel
theorem e00075 : slice 5 17 257 84737 84993 = SevenPrefixNumbers.s00075 := by decide +kernel
theorem e00076 : slice 5 17 257 84993 85249 = SevenPrefixNumbers.s00076 := by decide +kernel
theorem e00077 : slice 5 17 257 85249 85505 = SevenPrefixNumbers.s00077 := by decide +kernel
theorem e00078 : slice 5 17 257 85505 85761 = SevenPrefixNumbers.s00078 := by decide +kernel
theorem e00079 : slice 5 17 257 85761 86017 = SevenPrefixNumbers.s00079 := by decide +kernel
theorem e00080 : slice 5 17 257 86017 86273 = SevenPrefixNumbers.s00080 := by decide +kernel
theorem e00081 : slice 5 17 257 86273 86529 = SevenPrefixNumbers.s00081 := by decide +kernel
theorem e00082 : slice 5 17 257 86529 86785 = SevenPrefixNumbers.s00082 := by decide +kernel
theorem e00083 : slice 5 17 257 86785 87041 = SevenPrefixNumbers.s00083 := by decide +kernel
theorem e00084 : slice 5 17 257 87041 87297 = SevenPrefixNumbers.s00084 := by decide +kernel
theorem e00085 : slice 5 17 257 87297 87553 = SevenPrefixNumbers.s00085 := by decide +kernel
theorem e00086 : slice 5 17 257 87553 87809 = SevenPrefixNumbers.s00086 := by decide +kernel
theorem e00087 : slice 5 17 257 87809 88065 = SevenPrefixNumbers.s00087 := by decide +kernel
theorem e00088 : slice 5 17 257 88065 88321 = SevenPrefixNumbers.s00088 := by decide +kernel
theorem e00089 : slice 5 17 257 88321 88577 = SevenPrefixNumbers.s00089 := by decide +kernel
theorem e00090 : slice 5 17 257 88577 88833 = SevenPrefixNumbers.s00090 := by decide +kernel
theorem e00091 : slice 5 17 257 88833 89089 = SevenPrefixNumbers.s00091 := by decide +kernel
theorem e00092 : slice 5 17 257 89089 89345 = SevenPrefixNumbers.s00092 := by decide +kernel
theorem e00093 : slice 5 17 257 89345 89601 = SevenPrefixNumbers.s00093 := by decide +kernel
theorem e00094 : slice 5 17 257 89601 89857 = SevenPrefixNumbers.s00094 := by decide +kernel
theorem e00095 : slice 5 17 257 89857 90113 = SevenPrefixNumbers.s00095 := by decide +kernel
theorem e00096 : slice 5 17 257 90113 90369 = SevenPrefixNumbers.s00096 := by decide +kernel
theorem e00097 : slice 5 17 257 90369 90625 = SevenPrefixNumbers.s00097 := by decide +kernel
theorem e00098 : slice 5 17 257 90625 90881 = SevenPrefixNumbers.s00098 := by decide +kernel
theorem e00099 : slice 5 17 257 90881 91137 = SevenPrefixNumbers.s00099 := by decide +kernel
theorem e00100 : slice 5 17 257 91137 91393 = SevenPrefixNumbers.s00100 := by decide +kernel
theorem e00101 : slice 5 17 257 91393 91649 = SevenPrefixNumbers.s00101 := by decide +kernel
theorem e00102 : slice 5 17 257 91649 91905 = SevenPrefixNumbers.s00102 := by decide +kernel
theorem e00103 : slice 5 17 257 91905 92161 = SevenPrefixNumbers.s00103 := by decide +kernel
theorem e00104 : slice 5 17 257 92161 92417 = SevenPrefixNumbers.s00104 := by decide +kernel
theorem e00105 : slice 5 17 257 92417 92673 = SevenPrefixNumbers.s00105 := by decide +kernel
theorem e00106 : slice 5 17 257 92673 92929 = SevenPrefixNumbers.s00106 := by decide +kernel
theorem e00107 : slice 5 17 257 92929 93185 = SevenPrefixNumbers.s00107 := by decide +kernel
theorem e00108 : slice 5 17 257 93185 93441 = SevenPrefixNumbers.s00108 := by decide +kernel
theorem e00109 : slice 5 17 257 93441 93697 = SevenPrefixNumbers.s00109 := by decide +kernel
theorem e00110 : slice 5 17 257 93697 93953 = SevenPrefixNumbers.s00110 := by decide +kernel
theorem e00111 : slice 5 17 257 93953 94209 = SevenPrefixNumbers.s00111 := by decide +kernel
theorem e00112 : slice 5 17 257 94209 94465 = SevenPrefixNumbers.s00112 := by decide +kernel
theorem e00113 : slice 5 17 257 94465 94721 = SevenPrefixNumbers.s00113 := by decide +kernel
theorem e00114 : slice 5 17 257 94721 94977 = SevenPrefixNumbers.s00114 := by decide +kernel
theorem e00115 : slice 5 17 257 94977 95233 = SevenPrefixNumbers.s00115 := by decide +kernel
theorem e00116 : slice 5 17 257 95233 95489 = SevenPrefixNumbers.s00116 := by decide +kernel
theorem e00117 : slice 5 17 257 95489 95745 = SevenPrefixNumbers.s00117 := by decide +kernel
theorem e00118 : slice 5 17 257 95745 96001 = SevenPrefixNumbers.s00118 := by decide +kernel
theorem e00119 : slice 5 17 257 96001 96257 = SevenPrefixNumbers.s00119 := by decide +kernel
theorem e00120 : slice 5 17 257 96257 96513 = SevenPrefixNumbers.s00120 := by decide +kernel
theorem e00121 : slice 5 17 257 96513 96769 = SevenPrefixNumbers.s00121 := by decide +kernel
theorem e00122 : slice 5 17 257 96769 97025 = SevenPrefixNumbers.s00122 := by decide +kernel
theorem e00123 : slice 5 17 257 97025 97281 = SevenPrefixNumbers.s00123 := by decide +kernel
theorem e00124 : slice 5 17 257 97281 97537 = SevenPrefixNumbers.s00124 := by decide +kernel
theorem e00125 : slice 5 17 257 97537 97793 = SevenPrefixNumbers.s00125 := by decide +kernel
theorem e00126 : slice 5 17 257 97793 98049 = SevenPrefixNumbers.s00126 := by decide +kernel
theorem e00127 : slice 5 17 257 98049 98305 = SevenPrefixNumbers.s00127 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00128 : slice 5 17 257 98305 98561 = SevenPrefixNumbers.s00128 := by decide +kernel
theorem e00129 : slice 5 17 257 98561 98817 = SevenPrefixNumbers.s00129 := by decide +kernel
theorem e00130 : slice 5 17 257 98817 99073 = SevenPrefixNumbers.s00130 := by decide +kernel
theorem e00131 : slice 5 17 257 99073 99329 = SevenPrefixNumbers.s00131 := by decide +kernel
theorem e00132 : slice 5 17 257 99329 99585 = SevenPrefixNumbers.s00132 := by decide +kernel
theorem e00133 : slice 5 17 257 99585 99841 = SevenPrefixNumbers.s00133 := by decide +kernel
theorem e00134 : slice 5 17 257 99841 100097 = SevenPrefixNumbers.s00134 := by decide +kernel
theorem e00135 : slice 5 17 257 100097 100353 = SevenPrefixNumbers.s00135 := by decide +kernel
theorem e00136 : slice 5 17 257 100353 100609 = SevenPrefixNumbers.s00136 := by decide +kernel
theorem e00137 : slice 5 17 257 100609 100865 = SevenPrefixNumbers.s00137 := by decide +kernel
theorem e00138 : slice 5 17 257 100865 101121 = SevenPrefixNumbers.s00138 := by decide +kernel
theorem e00139 : slice 5 17 257 101121 101377 = SevenPrefixNumbers.s00139 := by decide +kernel
theorem e00140 : slice 5 17 257 101377 101633 = SevenPrefixNumbers.s00140 := by decide +kernel
theorem e00141 : slice 5 17 257 101633 101889 = SevenPrefixNumbers.s00141 := by decide +kernel
theorem e00142 : slice 5 17 257 101889 102145 = SevenPrefixNumbers.s00142 := by decide +kernel
theorem e00143 : slice 5 17 257 102145 102401 = SevenPrefixNumbers.s00143 := by decide +kernel
theorem e00144 : slice 5 17 257 102401 102657 = SevenPrefixNumbers.s00144 := by decide +kernel
theorem e00145 : slice 5 17 257 102657 102913 = SevenPrefixNumbers.s00145 := by decide +kernel
theorem e00146 : slice 5 17 257 102913 103169 = SevenPrefixNumbers.s00146 := by decide +kernel
theorem e00147 : slice 5 17 257 103169 103425 = SevenPrefixNumbers.s00147 := by decide +kernel
theorem e00148 : slice 5 17 257 103425 103681 = SevenPrefixNumbers.s00148 := by decide +kernel
theorem e00149 : slice 5 17 257 103681 103937 = SevenPrefixNumbers.s00149 := by decide +kernel
theorem e00150 : slice 5 17 257 103937 104193 = SevenPrefixNumbers.s00150 := by decide +kernel
theorem e00151 : slice 5 17 257 104193 104449 = SevenPrefixNumbers.s00151 := by decide +kernel
theorem e00152 : slice 5 17 257 104449 104705 = SevenPrefixNumbers.s00152 := by decide +kernel
theorem e00153 : slice 5 17 257 104705 104961 = SevenPrefixNumbers.s00153 := by decide +kernel
theorem e00154 : slice 5 17 257 104961 105217 = SevenPrefixNumbers.s00154 := by decide +kernel
theorem e00155 : slice 5 17 257 105217 105473 = SevenPrefixNumbers.s00155 := by decide +kernel
theorem e00156 : slice 5 17 257 105473 105729 = SevenPrefixNumbers.s00156 := by decide +kernel
theorem e00157 : slice 5 17 257 105729 105985 = SevenPrefixNumbers.s00157 := by decide +kernel
theorem e00158 : slice 5 17 257 105985 106241 = SevenPrefixNumbers.s00158 := by decide +kernel
theorem e00159 : slice 5 17 257 106241 106497 = SevenPrefixNumbers.s00159 := by decide +kernel
theorem e00160 : slice 5 17 257 106497 106753 = SevenPrefixNumbers.s00160 := by decide +kernel
theorem e00161 : slice 5 17 257 106753 107009 = SevenPrefixNumbers.s00161 := by decide +kernel
theorem e00162 : slice 5 17 257 107009 107265 = SevenPrefixNumbers.s00162 := by decide +kernel
theorem e00163 : slice 5 17 257 107265 107521 = SevenPrefixNumbers.s00163 := by decide +kernel
theorem e00164 : slice 5 17 257 107521 107777 = SevenPrefixNumbers.s00164 := by decide +kernel
theorem e00165 : slice 5 17 257 107777 108033 = SevenPrefixNumbers.s00165 := by decide +kernel
theorem e00166 : slice 5 17 257 108033 108289 = SevenPrefixNumbers.s00166 := by decide +kernel
theorem e00167 : slice 5 17 257 108289 108545 = SevenPrefixNumbers.s00167 := by decide +kernel
theorem e00168 : slice 5 17 257 108545 108801 = SevenPrefixNumbers.s00168 := by decide +kernel
theorem e00169 : slice 5 17 257 108801 109057 = SevenPrefixNumbers.s00169 := by decide +kernel
theorem e00170 : slice 5 17 257 109057 109313 = SevenPrefixNumbers.s00170 := by decide +kernel
theorem e00171 : slice 5 17 257 109313 109569 = SevenPrefixNumbers.s00171 := by decide +kernel
theorem e00172 : slice 5 17 257 109569 109825 = SevenPrefixNumbers.s00172 := by decide +kernel
theorem e00173 : slice 5 17 257 109825 110081 = SevenPrefixNumbers.s00173 := by decide +kernel
theorem e00174 : slice 5 17 257 110081 110337 = SevenPrefixNumbers.s00174 := by decide +kernel
theorem e00175 : slice 5 17 257 110337 110593 = SevenPrefixNumbers.s00175 := by decide +kernel
theorem e00176 : slice 5 17 257 110593 110849 = SevenPrefixNumbers.s00176 := by decide +kernel
theorem e00177 : slice 5 17 257 110849 111105 = SevenPrefixNumbers.s00177 := by decide +kernel
theorem e00178 : slice 5 17 257 111105 111361 = SevenPrefixNumbers.s00178 := by decide +kernel
theorem e00179 : slice 5 17 257 111361 111617 = SevenPrefixNumbers.s00179 := by decide +kernel
theorem e00180 : slice 5 17 257 111617 111873 = SevenPrefixNumbers.s00180 := by decide +kernel
theorem e00181 : slice 5 17 257 111873 112129 = SevenPrefixNumbers.s00181 := by decide +kernel
theorem e00182 : slice 5 17 257 112129 112385 = SevenPrefixNumbers.s00182 := by decide +kernel
theorem e00183 : slice 5 17 257 112385 112641 = SevenPrefixNumbers.s00183 := by decide +kernel
theorem e00184 : slice 5 17 257 112641 112897 = SevenPrefixNumbers.s00184 := by decide +kernel
theorem e00185 : slice 5 17 257 112897 113153 = SevenPrefixNumbers.s00185 := by decide +kernel
theorem e00186 : slice 5 17 257 113153 113409 = SevenPrefixNumbers.s00186 := by decide +kernel
theorem e00187 : slice 5 17 257 113409 113665 = SevenPrefixNumbers.s00187 := by decide +kernel
theorem e00188 : slice 5 17 257 113665 113921 = SevenPrefixNumbers.s00188 := by decide +kernel
theorem e00189 : slice 5 17 257 113921 114177 = SevenPrefixNumbers.s00189 := by decide +kernel
theorem e00190 : slice 5 17 257 114177 114433 = SevenPrefixNumbers.s00190 := by decide +kernel
theorem e00191 : slice 5 17 257 114433 114689 = SevenPrefixNumbers.s00191 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00192 : slice 5 17 257 114689 114945 = SevenPrefixNumbers.s00192 := by decide +kernel
theorem e00193 : slice 5 17 257 114945 115201 = SevenPrefixNumbers.s00193 := by decide +kernel
theorem e00194 : slice 5 17 257 115201 115457 = SevenPrefixNumbers.s00194 := by decide +kernel
theorem e00195 : slice 5 17 257 115457 115713 = SevenPrefixNumbers.s00195 := by decide +kernel
theorem e00196 : slice 5 17 257 115713 115969 = SevenPrefixNumbers.s00196 := by decide +kernel
theorem e00197 : slice 5 17 257 115969 116225 = SevenPrefixNumbers.s00197 := by decide +kernel
theorem e00198 : slice 5 17 257 116225 116481 = SevenPrefixNumbers.s00198 := by decide +kernel
theorem e00199 : slice 5 17 257 116481 116737 = SevenPrefixNumbers.s00199 := by decide +kernel
theorem e00200 : slice 5 17 257 116737 116993 = SevenPrefixNumbers.s00200 := by decide +kernel
theorem e00201 : slice 5 17 257 116993 117249 = SevenPrefixNumbers.s00201 := by decide +kernel
theorem e00202 : slice 5 17 257 117249 117505 = SevenPrefixNumbers.s00202 := by decide +kernel
theorem e00203 : slice 5 17 257 117505 117761 = SevenPrefixNumbers.s00203 := by decide +kernel
theorem e00204 : slice 5 17 257 117761 118017 = SevenPrefixNumbers.s00204 := by decide +kernel
theorem e00205 : slice 5 17 257 118017 118273 = SevenPrefixNumbers.s00205 := by decide +kernel
theorem e00206 : slice 5 17 257 118273 118529 = SevenPrefixNumbers.s00206 := by decide +kernel
theorem e00207 : slice 5 17 257 118529 118785 = SevenPrefixNumbers.s00207 := by decide +kernel
theorem e00208 : slice 5 17 257 118785 119041 = SevenPrefixNumbers.s00208 := by decide +kernel
theorem e00209 : slice 5 17 257 119041 119297 = SevenPrefixNumbers.s00209 := by decide +kernel
theorem e00210 : slice 5 17 257 119297 119553 = SevenPrefixNumbers.s00210 := by decide +kernel
theorem e00211 : slice 5 17 257 119553 119809 = SevenPrefixNumbers.s00211 := by decide +kernel
theorem e00212 : slice 5 17 257 119809 120065 = SevenPrefixNumbers.s00212 := by decide +kernel
theorem e00213 : slice 5 17 257 120065 120321 = SevenPrefixNumbers.s00213 := by decide +kernel
theorem e00214 : slice 5 17 257 120321 120577 = SevenPrefixNumbers.s00214 := by decide +kernel
theorem e00215 : slice 5 17 257 120577 120833 = SevenPrefixNumbers.s00215 := by decide +kernel
theorem e00216 : slice 5 17 257 120833 121089 = SevenPrefixNumbers.s00216 := by decide +kernel
theorem e00217 : slice 5 17 257 121089 121345 = SevenPrefixNumbers.s00217 := by decide +kernel
theorem e00218 : slice 5 17 257 121345 121601 = SevenPrefixNumbers.s00218 := by decide +kernel
theorem e00219 : slice 5 17 257 121601 121857 = SevenPrefixNumbers.s00219 := by decide +kernel
theorem e00220 : slice 5 17 257 121857 122113 = SevenPrefixNumbers.s00220 := by decide +kernel
theorem e00221 : slice 5 17 257 122113 122369 = SevenPrefixNumbers.s00221 := by decide +kernel
theorem e00222 : slice 5 17 257 122369 122625 = SevenPrefixNumbers.s00222 := by decide +kernel
theorem e00223 : slice 5 17 257 122625 122881 = SevenPrefixNumbers.s00223 := by decide +kernel
theorem e00224 : slice 5 17 257 122881 123137 = SevenPrefixNumbers.s00224 := by decide +kernel
theorem e00225 : slice 5 17 257 123137 123393 = SevenPrefixNumbers.s00225 := by decide +kernel
theorem e00226 : slice 5 17 257 123393 123649 = SevenPrefixNumbers.s00226 := by decide +kernel
theorem e00227 : slice 5 17 257 123649 123905 = SevenPrefixNumbers.s00227 := by decide +kernel
theorem e00228 : slice 5 17 257 123905 124161 = SevenPrefixNumbers.s00228 := by decide +kernel
theorem e00229 : slice 5 17 257 124161 124417 = SevenPrefixNumbers.s00229 := by decide +kernel
theorem e00230 : slice 5 17 257 124417 124673 = SevenPrefixNumbers.s00230 := by decide +kernel
theorem e00231 : slice 5 17 257 124673 124929 = SevenPrefixNumbers.s00231 := by decide +kernel
theorem e00232 : slice 5 17 257 124929 125185 = SevenPrefixNumbers.s00232 := by decide +kernel
theorem e00233 : slice 5 17 257 125185 125441 = SevenPrefixNumbers.s00233 := by decide +kernel
theorem e00234 : slice 5 17 257 125441 125697 = SevenPrefixNumbers.s00234 := by decide +kernel
theorem e00235 : slice 5 17 257 125697 125953 = SevenPrefixNumbers.s00235 := by decide +kernel
theorem e00236 : slice 5 17 257 125953 126209 = SevenPrefixNumbers.s00236 := by decide +kernel
theorem e00237 : slice 5 17 257 126209 126465 = SevenPrefixNumbers.s00237 := by decide +kernel
theorem e00238 : slice 5 17 257 126465 126721 = SevenPrefixNumbers.s00238 := by decide +kernel
theorem e00239 : slice 5 17 257 126721 126977 = SevenPrefixNumbers.s00239 := by decide +kernel
theorem e00240 : slice 5 17 257 126977 127233 = SevenPrefixNumbers.s00240 := by decide +kernel
theorem e00241 : slice 5 17 257 127233 127489 = SevenPrefixNumbers.s00241 := by decide +kernel
theorem e00242 : slice 5 17 257 127489 127745 = SevenPrefixNumbers.s00242 := by decide +kernel
theorem e00243 : slice 5 17 257 127745 128001 = SevenPrefixNumbers.s00243 := by decide +kernel
theorem e00244 : slice 5 17 257 128001 128257 = SevenPrefixNumbers.s00244 := by decide +kernel
theorem e00245 : slice 5 17 257 128257 128513 = SevenPrefixNumbers.s00245 := by decide +kernel
theorem e00246 : slice 5 17 257 128513 128769 = SevenPrefixNumbers.s00246 := by decide +kernel
theorem e00247 : slice 5 17 257 128769 129025 = SevenPrefixNumbers.s00247 := by decide +kernel
theorem e00248 : slice 5 17 257 129025 129281 = SevenPrefixNumbers.s00248 := by decide +kernel
theorem e00249 : slice 5 17 257 129281 129537 = SevenPrefixNumbers.s00249 := by decide +kernel
theorem e00250 : slice 5 17 257 129537 129793 = SevenPrefixNumbers.s00250 := by decide +kernel
theorem e00251 : slice 5 17 257 129793 130049 = SevenPrefixNumbers.s00251 := by decide +kernel
theorem e00252 : slice 5 17 257 130049 130305 = SevenPrefixNumbers.s00252 := by decide +kernel
theorem e00253 : slice 5 17 257 130305 130561 = SevenPrefixNumbers.s00253 := by decide +kernel
theorem e00254 : slice 5 17 257 130561 130817 = SevenPrefixNumbers.s00254 := by decide +kernel
theorem e00255 : slice 5 17 257 130817 131073 = SevenPrefixNumbers.s00255 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00256 : slice 5 17 257 131073 131329 = SevenPrefixNumbers.s00256 := by decide +kernel
theorem e00257 : slice 5 17 257 131329 131585 = SevenPrefixNumbers.s00257 := by decide +kernel
theorem e00258 : slice 5 17 257 131585 131841 = SevenPrefixNumbers.s00258 := by decide +kernel
theorem e00259 : slice 5 17 257 131841 132097 = SevenPrefixNumbers.s00259 := by decide +kernel
theorem e00260 : slice 5 17 257 132097 132353 = SevenPrefixNumbers.s00260 := by decide +kernel
theorem e00261 : slice 5 17 257 132353 132609 = SevenPrefixNumbers.s00261 := by decide +kernel
theorem e00262 : slice 5 17 257 132609 132865 = SevenPrefixNumbers.s00262 := by decide +kernel
theorem e00263 : slice 5 17 257 132865 133121 = SevenPrefixNumbers.s00263 := by decide +kernel
theorem e00264 : slice 5 17 257 133121 133377 = SevenPrefixNumbers.s00264 := by decide +kernel
theorem e00265 : slice 5 17 257 133377 133633 = SevenPrefixNumbers.s00265 := by decide +kernel
theorem e00266 : slice 5 17 257 133633 133889 = SevenPrefixNumbers.s00266 := by decide +kernel
theorem e00267 : slice 5 17 257 133889 134145 = SevenPrefixNumbers.s00267 := by decide +kernel
theorem e00268 : slice 5 17 257 134145 134401 = SevenPrefixNumbers.s00268 := by decide +kernel
theorem e00269 : slice 5 17 257 134401 134657 = SevenPrefixNumbers.s00269 := by decide +kernel
theorem e00270 : slice 5 17 257 134657 134913 = SevenPrefixNumbers.s00270 := by decide +kernel
theorem e00271 : slice 5 17 257 134913 135169 = SevenPrefixNumbers.s00271 := by decide +kernel
theorem e00272 : slice 5 17 257 135169 135425 = SevenPrefixNumbers.s00272 := by decide +kernel
theorem e00273 : slice 5 17 257 135425 135681 = SevenPrefixNumbers.s00273 := by decide +kernel
theorem e00274 : slice 5 17 257 135681 135937 = SevenPrefixNumbers.s00274 := by decide +kernel
theorem e00275 : slice 5 17 257 135937 136193 = SevenPrefixNumbers.s00275 := by decide +kernel
theorem e00276 : slice 5 17 257 136193 136449 = SevenPrefixNumbers.s00276 := by decide +kernel
theorem e00277 : slice 5 17 257 136449 136705 = SevenPrefixNumbers.s00277 := by decide +kernel
theorem e00278 : slice 5 17 257 136705 136961 = SevenPrefixNumbers.s00278 := by decide +kernel
theorem e00279 : slice 5 17 257 136961 137217 = SevenPrefixNumbers.s00279 := by decide +kernel
theorem e00280 : slice 5 17 257 137217 137473 = SevenPrefixNumbers.s00280 := by decide +kernel
theorem e00281 : slice 5 17 257 137473 137729 = SevenPrefixNumbers.s00281 := by decide +kernel
theorem e00282 : slice 5 17 257 137729 137985 = SevenPrefixNumbers.s00282 := by decide +kernel
theorem e00283 : slice 5 17 257 137985 138241 = SevenPrefixNumbers.s00283 := by decide +kernel
theorem e00284 : slice 5 17 257 138241 138497 = SevenPrefixNumbers.s00284 := by decide +kernel
theorem e00285 : slice 5 17 257 138497 138753 = SevenPrefixNumbers.s00285 := by decide +kernel
theorem e00286 : slice 5 17 257 138753 139009 = SevenPrefixNumbers.s00286 := by decide +kernel
theorem e00287 : slice 5 17 257 139009 139265 = SevenPrefixNumbers.s00287 := by decide +kernel
theorem e00288 : slice 5 17 257 139265 139521 = SevenPrefixNumbers.s00288 := by decide +kernel
theorem e00289 : slice 5 17 257 139521 139777 = SevenPrefixNumbers.s00289 := by decide +kernel
theorem e00290 : slice 5 17 257 139777 140033 = SevenPrefixNumbers.s00290 := by decide +kernel
theorem e00291 : slice 5 17 257 140033 140289 = SevenPrefixNumbers.s00291 := by decide +kernel
theorem e00292 : slice 5 17 257 140289 140545 = SevenPrefixNumbers.s00292 := by decide +kernel
theorem e00293 : slice 5 17 257 140545 140801 = SevenPrefixNumbers.s00293 := by decide +kernel
theorem e00294 : slice 5 17 257 140801 141057 = SevenPrefixNumbers.s00294 := by decide +kernel
theorem e00295 : slice 5 17 257 141057 141313 = SevenPrefixNumbers.s00295 := by decide +kernel
theorem e00296 : slice 5 17 257 141313 141569 = SevenPrefixNumbers.s00296 := by decide +kernel
theorem e00297 : slice 5 17 257 141569 141825 = SevenPrefixNumbers.s00297 := by decide +kernel
theorem e00298 : slice 5 17 257 141825 142081 = SevenPrefixNumbers.s00298 := by decide +kernel
theorem e00299 : slice 5 17 257 142081 142337 = SevenPrefixNumbers.s00299 := by decide +kernel
theorem e00300 : slice 5 17 257 142337 142593 = SevenPrefixNumbers.s00300 := by decide +kernel
theorem e00301 : slice 5 17 257 142593 142849 = SevenPrefixNumbers.s00301 := by decide +kernel
theorem e00302 : slice 5 17 257 142849 143105 = SevenPrefixNumbers.s00302 := by decide +kernel
theorem e00303 : slice 5 17 257 143105 143361 = SevenPrefixNumbers.s00303 := by decide +kernel
theorem e00304 : slice 5 17 257 143361 143617 = SevenPrefixNumbers.s00304 := by decide +kernel
theorem e00305 : slice 5 17 257 143617 143873 = SevenPrefixNumbers.s00305 := by decide +kernel
theorem e00306 : slice 5 17 257 143873 144129 = SevenPrefixNumbers.s00306 := by decide +kernel
theorem e00307 : slice 5 17 257 144129 144385 = SevenPrefixNumbers.s00307 := by decide +kernel
theorem e00308 : slice 5 17 257 144385 144641 = SevenPrefixNumbers.s00308 := by decide +kernel
theorem e00309 : slice 5 17 257 144641 144897 = SevenPrefixNumbers.s00309 := by decide +kernel
theorem e00310 : slice 5 17 257 144897 145153 = SevenPrefixNumbers.s00310 := by decide +kernel
theorem e00311 : slice 5 17 257 145153 145409 = SevenPrefixNumbers.s00311 := by decide +kernel
theorem e00312 : slice 5 17 257 145409 145665 = SevenPrefixNumbers.s00312 := by decide +kernel
theorem e00313 : slice 5 17 257 145665 145921 = SevenPrefixNumbers.s00313 := by decide +kernel
theorem e00314 : slice 5 17 257 145921 146177 = SevenPrefixNumbers.s00314 := by decide +kernel
theorem e00315 : slice 5 17 257 146177 146433 = SevenPrefixNumbers.s00315 := by decide +kernel
theorem e00316 : slice 5 17 257 146433 146689 = SevenPrefixNumbers.s00316 := by decide +kernel
theorem e00317 : slice 5 17 257 146689 146945 = SevenPrefixNumbers.s00317 := by decide +kernel
theorem e00318 : slice 5 17 257 146945 147201 = SevenPrefixNumbers.s00318 := by decide +kernel
theorem e00319 : slice 5 17 257 147201 147457 = SevenPrefixNumbers.s00319 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00320 : slice 5 17 257 147457 147713 = SevenPrefixNumbers.s00320 := by decide +kernel
theorem e00321 : slice 5 17 257 147713 147969 = SevenPrefixNumbers.s00321 := by decide +kernel
theorem e00322 : slice 5 17 257 147969 148225 = SevenPrefixNumbers.s00322 := by decide +kernel
theorem e00323 : slice 5 17 257 148225 148481 = SevenPrefixNumbers.s00323 := by decide +kernel
theorem e00324 : slice 5 17 257 148481 148737 = SevenPrefixNumbers.s00324 := by decide +kernel
theorem e00325 : slice 5 17 257 148737 148993 = SevenPrefixNumbers.s00325 := by decide +kernel
theorem e00326 : slice 5 17 257 148993 149249 = SevenPrefixNumbers.s00326 := by decide +kernel
theorem e00327 : slice 5 17 257 149249 149505 = SevenPrefixNumbers.s00327 := by decide +kernel
theorem e00328 : slice 5 17 257 149505 149761 = SevenPrefixNumbers.s00328 := by decide +kernel
theorem e00329 : slice 5 17 257 149761 150017 = SevenPrefixNumbers.s00329 := by decide +kernel
theorem e00330 : slice 5 17 257 150017 150273 = SevenPrefixNumbers.s00330 := by decide +kernel
theorem e00331 : slice 5 17 257 150273 150529 = SevenPrefixNumbers.s00331 := by decide +kernel
theorem e00332 : slice 5 17 257 150529 150785 = SevenPrefixNumbers.s00332 := by decide +kernel
theorem e00333 : slice 5 17 257 150785 151041 = SevenPrefixNumbers.s00333 := by decide +kernel
theorem e00334 : slice 5 17 257 151041 151297 = SevenPrefixNumbers.s00334 := by decide +kernel
theorem e00335 : slice 5 17 257 151297 151553 = SevenPrefixNumbers.s00335 := by decide +kernel
theorem e00336 : slice 5 17 257 151553 151809 = SevenPrefixNumbers.s00336 := by decide +kernel
theorem e00337 : slice 5 17 257 151809 152065 = SevenPrefixNumbers.s00337 := by decide +kernel
theorem e00338 : slice 5 17 257 152065 152321 = SevenPrefixNumbers.s00338 := by decide +kernel
theorem e00339 : slice 5 17 257 152321 152577 = SevenPrefixNumbers.s00339 := by decide +kernel
theorem e00340 : slice 5 17 257 152577 152833 = SevenPrefixNumbers.s00340 := by decide +kernel
theorem e00341 : slice 5 17 257 152833 153089 = SevenPrefixNumbers.s00341 := by decide +kernel
theorem e00342 : slice 5 17 257 153089 153345 = SevenPrefixNumbers.s00342 := by decide +kernel
theorem e00343 : slice 5 17 257 153345 153601 = SevenPrefixNumbers.s00343 := by decide +kernel
theorem e00344 : slice 5 17 257 153601 153857 = SevenPrefixNumbers.s00344 := by decide +kernel
theorem e00345 : slice 5 17 257 153857 154113 = SevenPrefixNumbers.s00345 := by decide +kernel
theorem e00346 : slice 5 17 257 154113 154369 = SevenPrefixNumbers.s00346 := by decide +kernel
theorem e00347 : slice 5 17 257 154369 154625 = SevenPrefixNumbers.s00347 := by decide +kernel
theorem e00348 : slice 5 17 257 154625 154881 = SevenPrefixNumbers.s00348 := by decide +kernel
theorem e00349 : slice 5 17 257 154881 155137 = SevenPrefixNumbers.s00349 := by decide +kernel
theorem e00350 : slice 5 17 257 155137 155393 = SevenPrefixNumbers.s00350 := by decide +kernel
theorem e00351 : slice 5 17 257 155393 155649 = SevenPrefixNumbers.s00351 := by decide +kernel
theorem e00352 : slice 5 17 257 155649 155905 = SevenPrefixNumbers.s00352 := by decide +kernel
theorem e00353 : slice 5 17 257 155905 156161 = SevenPrefixNumbers.s00353 := by decide +kernel
theorem e00354 : slice 5 17 257 156161 156417 = SevenPrefixNumbers.s00354 := by decide +kernel
theorem e00355 : slice 5 17 257 156417 156673 = SevenPrefixNumbers.s00355 := by decide +kernel
theorem e00356 : slice 5 17 257 156673 156929 = SevenPrefixNumbers.s00356 := by decide +kernel
theorem e00357 : slice 5 17 257 156929 157185 = SevenPrefixNumbers.s00357 := by decide +kernel
theorem e00358 : slice 5 17 257 157185 157441 = SevenPrefixNumbers.s00358 := by decide +kernel
theorem e00359 : slice 5 17 257 157441 157697 = SevenPrefixNumbers.s00359 := by decide +kernel
theorem e00360 : slice 5 17 257 157697 157953 = SevenPrefixNumbers.s00360 := by decide +kernel
theorem e00361 : slice 5 17 257 157953 158209 = SevenPrefixNumbers.s00361 := by decide +kernel
theorem e00362 : slice 5 17 257 158209 158465 = SevenPrefixNumbers.s00362 := by decide +kernel
theorem e00363 : slice 5 17 257 158465 158721 = SevenPrefixNumbers.s00363 := by decide +kernel
theorem e00364 : slice 5 17 257 158721 158977 = SevenPrefixNumbers.s00364 := by decide +kernel
theorem e00365 : slice 5 17 257 158977 159233 = SevenPrefixNumbers.s00365 := by decide +kernel
theorem e00366 : slice 5 17 257 159233 159489 = SevenPrefixNumbers.s00366 := by decide +kernel
theorem e00367 : slice 5 17 257 159489 159745 = SevenPrefixNumbers.s00367 := by decide +kernel
theorem e00368 : slice 5 17 257 159745 160001 = SevenPrefixNumbers.s00368 := by decide +kernel
theorem e00369 : slice 5 17 257 160001 160257 = SevenPrefixNumbers.s00369 := by decide +kernel
theorem e00370 : slice 5 17 257 160257 160513 = SevenPrefixNumbers.s00370 := by decide +kernel
theorem e00371 : slice 5 17 257 160513 160769 = SevenPrefixNumbers.s00371 := by decide +kernel
theorem e00372 : slice 5 17 257 160769 161025 = SevenPrefixNumbers.s00372 := by decide +kernel
theorem e00373 : slice 5 17 257 161025 161281 = SevenPrefixNumbers.s00373 := by decide +kernel
theorem e00374 : slice 5 17 257 161281 161537 = SevenPrefixNumbers.s00374 := by decide +kernel
theorem e00375 : slice 5 17 257 161537 161793 = SevenPrefixNumbers.s00375 := by decide +kernel
theorem e00376 : slice 5 17 257 161793 162049 = SevenPrefixNumbers.s00376 := by decide +kernel
theorem e00377 : slice 5 17 257 162049 162305 = SevenPrefixNumbers.s00377 := by decide +kernel
theorem e00378 : slice 5 17 257 162305 162561 = SevenPrefixNumbers.s00378 := by decide +kernel
theorem e00379 : slice 5 17 257 162561 162817 = SevenPrefixNumbers.s00379 := by decide +kernel
theorem e00380 : slice 5 17 257 162817 163073 = SevenPrefixNumbers.s00380 := by decide +kernel
theorem e00381 : slice 5 17 257 163073 163329 = SevenPrefixNumbers.s00381 := by decide +kernel
theorem e00382 : slice 5 17 257 163329 163585 = SevenPrefixNumbers.s00382 := by decide +kernel
theorem e00383 : slice 5 17 257 163585 163841 = SevenPrefixNumbers.s00383 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00384 : slice 5 17 257 163841 164097 = SevenPrefixNumbers.s00384 := by decide +kernel
theorem e00385 : slice 5 17 257 164097 164353 = SevenPrefixNumbers.s00385 := by decide +kernel
theorem e00386 : slice 5 17 257 164353 164609 = SevenPrefixNumbers.s00386 := by decide +kernel
theorem e00387 : slice 5 17 257 164609 164865 = SevenPrefixNumbers.s00387 := by decide +kernel
theorem e00388 : slice 5 17 257 164865 165121 = SevenPrefixNumbers.s00388 := by decide +kernel
theorem e00389 : slice 5 17 257 165121 165377 = SevenPrefixNumbers.s00389 := by decide +kernel
theorem e00390 : slice 5 17 257 165377 165633 = SevenPrefixNumbers.s00390 := by decide +kernel
theorem e00391 : slice 5 17 257 165633 165889 = SevenPrefixNumbers.s00391 := by decide +kernel
theorem e00392 : slice 5 17 257 165889 166145 = SevenPrefixNumbers.s00392 := by decide +kernel
theorem e00393 : slice 5 17 257 166145 166401 = SevenPrefixNumbers.s00393 := by decide +kernel
theorem e00394 : slice 5 17 257 166401 166657 = SevenPrefixNumbers.s00394 := by decide +kernel
theorem e00395 : slice 5 17 257 166657 166913 = SevenPrefixNumbers.s00395 := by decide +kernel
theorem e00396 : slice 5 17 257 166913 167169 = SevenPrefixNumbers.s00396 := by decide +kernel
theorem e00397 : slice 5 17 257 167169 167425 = SevenPrefixNumbers.s00397 := by decide +kernel
theorem e00398 : slice 5 17 257 167425 167681 = SevenPrefixNumbers.s00398 := by decide +kernel
theorem e00399 : slice 5 17 257 167681 167937 = SevenPrefixNumbers.s00399 := by decide +kernel
theorem e00400 : slice 5 17 257 167937 168193 = SevenPrefixNumbers.s00400 := by decide +kernel
theorem e00401 : slice 5 17 257 168193 168449 = SevenPrefixNumbers.s00401 := by decide +kernel
theorem e00402 : slice 5 17 257 168449 168705 = SevenPrefixNumbers.s00402 := by decide +kernel
theorem e00403 : slice 5 17 257 168705 168961 = SevenPrefixNumbers.s00403 := by decide +kernel
theorem e00404 : slice 5 17 257 168961 169217 = SevenPrefixNumbers.s00404 := by decide +kernel
theorem e00405 : slice 5 17 257 169217 169473 = SevenPrefixNumbers.s00405 := by decide +kernel
theorem e00406 : slice 5 17 257 169473 169729 = SevenPrefixNumbers.s00406 := by decide +kernel
theorem e00407 : slice 5 17 257 169729 169985 = SevenPrefixNumbers.s00407 := by decide +kernel
theorem e00408 : slice 5 17 257 169985 170241 = SevenPrefixNumbers.s00408 := by decide +kernel
theorem e00409 : slice 5 17 257 170241 170497 = SevenPrefixNumbers.s00409 := by decide +kernel
theorem e00410 : slice 5 17 257 170497 170753 = SevenPrefixNumbers.s00410 := by decide +kernel
theorem e00411 : slice 5 17 257 170753 171009 = SevenPrefixNumbers.s00411 := by decide +kernel
theorem e00412 : slice 5 17 257 171009 171265 = SevenPrefixNumbers.s00412 := by decide +kernel
theorem e00413 : slice 5 17 257 171265 171521 = SevenPrefixNumbers.s00413 := by decide +kernel
theorem e00414 : slice 5 17 257 171521 171777 = SevenPrefixNumbers.s00414 := by decide +kernel
theorem e00415 : slice 5 17 257 171777 172033 = SevenPrefixNumbers.s00415 := by decide +kernel
theorem e00416 : slice 5 17 257 172033 172289 = SevenPrefixNumbers.s00416 := by decide +kernel
theorem e00417 : slice 5 17 257 172289 172545 = SevenPrefixNumbers.s00417 := by decide +kernel
theorem e00418 : slice 5 17 257 172545 172801 = SevenPrefixNumbers.s00418 := by decide +kernel
theorem e00419 : slice 5 17 257 172801 173057 = SevenPrefixNumbers.s00419 := by decide +kernel
theorem e00420 : slice 5 17 257 173057 173313 = SevenPrefixNumbers.s00420 := by decide +kernel
theorem e00421 : slice 5 17 257 173313 173569 = SevenPrefixNumbers.s00421 := by decide +kernel
theorem e00422 : slice 5 17 257 173569 173825 = SevenPrefixNumbers.s00422 := by decide +kernel
theorem e00423 : slice 5 17 257 173825 174081 = SevenPrefixNumbers.s00423 := by decide +kernel
theorem e00424 : slice 5 17 257 174081 174337 = SevenPrefixNumbers.s00424 := by decide +kernel
theorem e00425 : slice 5 17 257 174337 174593 = SevenPrefixNumbers.s00425 := by decide +kernel
theorem e00426 : slice 5 17 257 174593 174849 = SevenPrefixNumbers.s00426 := by decide +kernel
theorem e00427 : slice 5 17 257 174849 175105 = SevenPrefixNumbers.s00427 := by decide +kernel
theorem e00428 : slice 5 17 257 175105 175361 = SevenPrefixNumbers.s00428 := by decide +kernel
theorem e00429 : slice 5 17 257 175361 175617 = SevenPrefixNumbers.s00429 := by decide +kernel
theorem e00430 : slice 5 17 257 175617 175873 = SevenPrefixNumbers.s00430 := by decide +kernel
theorem e00431 : slice 5 17 257 175873 176129 = SevenPrefixNumbers.s00431 := by decide +kernel
theorem e00432 : slice 5 17 257 176129 176385 = SevenPrefixNumbers.s00432 := by decide +kernel
theorem e00433 : slice 5 17 257 176385 176641 = SevenPrefixNumbers.s00433 := by decide +kernel
theorem e00434 : slice 5 17 257 176641 176897 = SevenPrefixNumbers.s00434 := by decide +kernel
theorem e00435 : slice 5 17 257 176897 177153 = SevenPrefixNumbers.s00435 := by decide +kernel
theorem e00436 : slice 5 17 257 177153 177409 = SevenPrefixNumbers.s00436 := by decide +kernel
theorem e00437 : slice 5 17 257 177409 177665 = SevenPrefixNumbers.s00437 := by decide +kernel
theorem e00438 : slice 5 17 257 177665 177921 = SevenPrefixNumbers.s00438 := by decide +kernel
theorem e00439 : slice 5 17 257 177921 178177 = SevenPrefixNumbers.s00439 := by decide +kernel
theorem e00440 : slice 5 17 257 178177 178433 = SevenPrefixNumbers.s00440 := by decide +kernel
theorem e00441 : slice 5 17 257 178433 178689 = SevenPrefixNumbers.s00441 := by decide +kernel
theorem e00442 : slice 5 17 257 178689 178945 = SevenPrefixNumbers.s00442 := by decide +kernel
theorem e00443 : slice 5 17 257 178945 179201 = SevenPrefixNumbers.s00443 := by decide +kernel
theorem e00444 : slice 5 17 257 179201 179457 = SevenPrefixNumbers.s00444 := by decide +kernel
theorem e00445 : slice 5 17 257 179457 179713 = SevenPrefixNumbers.s00445 := by decide +kernel
theorem e00446 : slice 5 17 257 179713 179969 = SevenPrefixNumbers.s00446 := by decide +kernel
theorem e00447 : slice 5 17 257 179969 180225 = SevenPrefixNumbers.s00447 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00448 : slice 5 17 257 180225 180481 = SevenPrefixNumbers.s00448 := by decide +kernel
theorem e00449 : slice 5 17 257 180481 180737 = SevenPrefixNumbers.s00449 := by decide +kernel
theorem e00450 : slice 5 17 257 180737 180993 = SevenPrefixNumbers.s00450 := by decide +kernel
theorem e00451 : slice 5 17 257 180993 181249 = SevenPrefixNumbers.s00451 := by decide +kernel
theorem e00452 : slice 5 17 257 181249 181505 = SevenPrefixNumbers.s00452 := by decide +kernel
theorem e00453 : slice 5 17 257 181505 181761 = SevenPrefixNumbers.s00453 := by decide +kernel
theorem e00454 : slice 5 17 257 181761 182017 = SevenPrefixNumbers.s00454 := by decide +kernel
theorem e00455 : slice 5 17 257 182017 182273 = SevenPrefixNumbers.s00455 := by decide +kernel
theorem e00456 : slice 5 17 257 182273 182529 = SevenPrefixNumbers.s00456 := by decide +kernel
theorem e00457 : slice 5 17 257 182529 182785 = SevenPrefixNumbers.s00457 := by decide +kernel
theorem e00458 : slice 5 17 257 182785 183041 = SevenPrefixNumbers.s00458 := by decide +kernel
theorem e00459 : slice 5 17 257 183041 183297 = SevenPrefixNumbers.s00459 := by decide +kernel
theorem e00460 : slice 5 17 257 183297 183553 = SevenPrefixNumbers.s00460 := by decide +kernel
theorem e00461 : slice 5 17 257 183553 183809 = SevenPrefixNumbers.s00461 := by decide +kernel
theorem e00462 : slice 5 17 257 183809 184065 = SevenPrefixNumbers.s00462 := by decide +kernel
theorem e00463 : slice 5 17 257 184065 184321 = SevenPrefixNumbers.s00463 := by decide +kernel
theorem e00464 : slice 5 17 257 184321 184577 = SevenPrefixNumbers.s00464 := by decide +kernel
theorem e00465 : slice 5 17 257 184577 184833 = SevenPrefixNumbers.s00465 := by decide +kernel
theorem e00466 : slice 5 17 257 184833 185089 = SevenPrefixNumbers.s00466 := by decide +kernel
theorem e00467 : slice 5 17 257 185089 185345 = SevenPrefixNumbers.s00467 := by decide +kernel
theorem e00468 : slice 5 17 257 185345 185601 = SevenPrefixNumbers.s00468 := by decide +kernel
theorem e00469 : slice 5 17 257 185601 185857 = SevenPrefixNumbers.s00469 := by decide +kernel
theorem e00470 : slice 5 17 257 185857 186113 = SevenPrefixNumbers.s00470 := by decide +kernel
theorem e00471 : slice 5 17 257 186113 186369 = SevenPrefixNumbers.s00471 := by decide +kernel
theorem e00472 : slice 5 17 257 186369 186625 = SevenPrefixNumbers.s00472 := by decide +kernel
theorem e00473 : slice 5 17 257 186625 186881 = SevenPrefixNumbers.s00473 := by decide +kernel
theorem e00474 : slice 5 17 257 186881 187137 = SevenPrefixNumbers.s00474 := by decide +kernel
theorem e00475 : slice 5 17 257 187137 187393 = SevenPrefixNumbers.s00475 := by decide +kernel
theorem e00476 : slice 5 17 257 187393 187649 = SevenPrefixNumbers.s00476 := by decide +kernel
theorem e00477 : slice 5 17 257 187649 187905 = SevenPrefixNumbers.s00477 := by decide +kernel
theorem e00478 : slice 5 17 257 187905 188161 = SevenPrefixNumbers.s00478 := by decide +kernel
theorem e00479 : slice 5 17 257 188161 188417 = SevenPrefixNumbers.s00479 := by decide +kernel
theorem e00480 : slice 5 17 257 188417 188673 = SevenPrefixNumbers.s00480 := by decide +kernel
theorem e00481 : slice 5 17 257 188673 188929 = SevenPrefixNumbers.s00481 := by decide +kernel
theorem e00482 : slice 5 17 257 188929 189185 = SevenPrefixNumbers.s00482 := by decide +kernel
theorem e00483 : slice 5 17 257 189185 189441 = SevenPrefixNumbers.s00483 := by decide +kernel
theorem e00484 : slice 5 17 257 189441 189697 = SevenPrefixNumbers.s00484 := by decide +kernel
theorem e00485 : slice 5 17 257 189697 189953 = SevenPrefixNumbers.s00485 := by decide +kernel
theorem e00486 : slice 5 17 257 189953 190209 = SevenPrefixNumbers.s00486 := by decide +kernel
theorem e00487 : slice 5 17 257 190209 190465 = SevenPrefixNumbers.s00487 := by decide +kernel
theorem e00488 : slice 5 17 257 190465 190721 = SevenPrefixNumbers.s00488 := by decide +kernel
theorem e00489 : slice 5 17 257 190721 190977 = SevenPrefixNumbers.s00489 := by decide +kernel
theorem e00490 : slice 5 17 257 190977 191233 = SevenPrefixNumbers.s00490 := by decide +kernel
theorem e00491 : slice 5 17 257 191233 191489 = SevenPrefixNumbers.s00491 := by decide +kernel
theorem e00492 : slice 5 17 257 191489 191745 = SevenPrefixNumbers.s00492 := by decide +kernel
theorem e00493 : slice 5 17 257 191745 192001 = SevenPrefixNumbers.s00493 := by decide +kernel
theorem e00494 : slice 5 17 257 192001 192257 = SevenPrefixNumbers.s00494 := by decide +kernel
theorem e00495 : slice 5 17 257 192257 192513 = SevenPrefixNumbers.s00495 := by decide +kernel
theorem e00496 : slice 5 17 257 192513 192769 = SevenPrefixNumbers.s00496 := by decide +kernel
theorem e00497 : slice 5 17 257 192769 193025 = SevenPrefixNumbers.s00497 := by decide +kernel
theorem e00498 : slice 5 17 257 193025 193281 = SevenPrefixNumbers.s00498 := by decide +kernel
theorem e00499 : slice 5 17 257 193281 193537 = SevenPrefixNumbers.s00499 := by decide +kernel
theorem e00500 : slice 5 17 257 193537 193793 = SevenPrefixNumbers.s00500 := by decide +kernel
theorem e00501 : slice 5 17 257 193793 194049 = SevenPrefixNumbers.s00501 := by decide +kernel
theorem e00502 : slice 5 17 257 194049 194305 = SevenPrefixNumbers.s00502 := by decide +kernel
theorem e00503 : slice 5 17 257 194305 194561 = SevenPrefixNumbers.s00503 := by decide +kernel
theorem e00504 : slice 5 17 257 194561 194817 = SevenPrefixNumbers.s00504 := by decide +kernel
theorem e00505 : slice 5 17 257 194817 195073 = SevenPrefixNumbers.s00505 := by decide +kernel
theorem e00506 : slice 5 17 257 195073 195329 = SevenPrefixNumbers.s00506 := by decide +kernel
theorem e00507 : slice 5 17 257 195329 195585 = SevenPrefixNumbers.s00507 := by decide +kernel
theorem e00508 : slice 5 17 257 195585 195841 = SevenPrefixNumbers.s00508 := by decide +kernel
theorem e00509 : slice 5 17 257 195841 196097 = SevenPrefixNumbers.s00509 := by decide +kernel
theorem e00510 : slice 5 17 257 196097 196353 = SevenPrefixNumbers.s00510 := by decide +kernel
theorem e00511 : slice 5 17 257 196353 196609 = SevenPrefixNumbers.s00511 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00000 : s00000.all (checked 5 17 257) = true := by decide +kernel
theorem c00001 : s00001.all (checked 5 17 257) = true := by decide +kernel
theorem c00002 : s00002.all (checked 5 17 257) = true := by decide +kernel
theorem c00003 : s00003.all (checked 5 17 257) = true := by decide +kernel
theorem c00004 : s00004.all (checked 5 17 257) = true := by decide +kernel
theorem c00005 : s00005.all (checked 5 17 257) = true := by decide +kernel
theorem c00006 : s00006.all (checked 5 17 257) = true := by decide +kernel
theorem c00007 : s00007.all (checked 5 17 257) = true := by decide +kernel
theorem c00008 : s00008.all (checked 5 17 257) = true := by decide +kernel
theorem c00009 : s00009.all (checked 5 17 257) = true := by decide +kernel
theorem c00010 : s00010.all (checked 5 17 257) = true := by decide +kernel
theorem c00011 : s00011.all (checked 5 17 257) = true := by decide +kernel
theorem c00012 : s00012.all (checked 5 17 257) = true := by decide +kernel
theorem c00013 : s00013.all (checked 5 17 257) = true := by decide +kernel
theorem c00014 : s00014.all (checked 5 17 257) = true := by decide +kernel
theorem c00015 : s00015.all (checked 5 17 257) = true := by decide +kernel
theorem c00016 : s00016.all (checked 5 17 257) = true := by decide +kernel
theorem c00017 : s00017.all (checked 5 17 257) = true := by decide +kernel
theorem c00018 : s00018.all (checked 5 17 257) = true := by decide +kernel
theorem c00019 : s00019.all (checked 5 17 257) = true := by decide +kernel
theorem c00020 : s00020.all (checked 5 17 257) = true := by decide +kernel
theorem c00021 : s00021.all (checked 5 17 257) = true := by decide +kernel
theorem c00022 : s00022.all (checked 5 17 257) = true := by decide +kernel
theorem c00023 : s00023.all (checked 5 17 257) = true := by decide +kernel
theorem c00024 : s00024.all (checked 5 17 257) = true := by decide +kernel
theorem c00025 : s00025.all (checked 5 17 257) = true := by decide +kernel
theorem c00026 : s00026.all (checked 5 17 257) = true := by decide +kernel
theorem c00027 : s00027.all (checked 5 17 257) = true := by decide +kernel
theorem c00028 : s00028.all (checked 5 17 257) = true := by decide +kernel
theorem c00029 : s00029.all (checked 5 17 257) = true := by decide +kernel
theorem c00030 : s00030.all (checked 5 17 257) = true := by decide +kernel
theorem c00031 : s00031.all (checked 5 17 257) = true := by decide +kernel
theorem c00032 : s00032.all (checked 5 17 257) = true := by decide +kernel
theorem c00033 : s00033.all (checked 5 17 257) = true := by decide +kernel
theorem c00034 : s00034.all (checked 5 17 257) = true := by decide +kernel
theorem c00035 : s00035.all (checked 5 17 257) = true := by decide +kernel
theorem c00036 : s00036.all (checked 5 17 257) = true := by decide +kernel
theorem c00037 : s00037.all (checked 5 17 257) = true := by decide +kernel
theorem c00038 : s00038.all (checked 5 17 257) = true := by decide +kernel
theorem c00039 : s00039.all (checked 5 17 257) = true := by decide +kernel
theorem c00040 : s00040.all (checked 5 17 257) = true := by decide +kernel
theorem c00041 : s00041.all (checked 5 17 257) = true := by decide +kernel
theorem c00042 : s00042.all (checked 5 17 257) = true := by decide +kernel
theorem c00043 : s00043.all (checked 5 17 257) = true := by decide +kernel
theorem c00044 : s00044.all (checked 5 17 257) = true := by decide +kernel
theorem c00045 : s00045.all (checked 5 17 257) = true := by decide +kernel
theorem c00046 : s00046.all (checked 5 17 257) = true := by decide +kernel
theorem c00047 : s00047.all (checked 5 17 257) = true := by decide +kernel
theorem c00048 : s00048.all (checked 5 17 257) = true := by decide +kernel
theorem c00049 : s00049.all (checked 5 17 257) = true := by decide +kernel
theorem c00050 : s00050.all (checked 5 17 257) = true := by decide +kernel
theorem c00051 : s00051.all (checked 5 17 257) = true := by decide +kernel
theorem c00052 : s00052.all (checked 5 17 257) = true := by decide +kernel
theorem c00053 : s00053.all (checked 5 17 257) = true := by decide +kernel
theorem c00054 : s00054.all (checked 5 17 257) = true := by decide +kernel
theorem c00055 : s00055.all (checked 5 17 257) = true := by decide +kernel
theorem c00056 : s00056.all (checked 5 17 257) = true := by decide +kernel
theorem c00057 : s00057.all (checked 5 17 257) = true := by decide +kernel
theorem c00058 : s00058.all (checked 5 17 257) = true := by decide +kernel
theorem c00059 : s00059.all (checked 5 17 257) = true := by decide +kernel
theorem c00060 : s00060.all (checked 5 17 257) = true := by decide +kernel
theorem c00061 : s00061.all (checked 5 17 257) = true := by decide +kernel
theorem c00062 : s00062.all (checked 5 17 257) = true := by decide +kernel
theorem c00063 : s00063.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00064 : s00064.all (checked 5 17 257) = true := by decide +kernel
theorem c00065 : s00065.all (checked 5 17 257) = true := by decide +kernel
theorem c00066 : s00066.all (checked 5 17 257) = true := by decide +kernel
theorem c00067 : s00067.all (checked 5 17 257) = true := by decide +kernel
theorem c00068 : s00068.all (checked 5 17 257) = true := by decide +kernel
theorem c00069 : s00069.all (checked 5 17 257) = true := by decide +kernel
theorem c00070 : s00070.all (checked 5 17 257) = true := by decide +kernel
theorem c00071 : s00071.all (checked 5 17 257) = true := by decide +kernel
theorem c00072 : s00072.all (checked 5 17 257) = true := by decide +kernel
theorem c00073 : s00073.all (checked 5 17 257) = true := by decide +kernel
theorem c00074 : s00074.all (checked 5 17 257) = true := by decide +kernel
theorem c00075 : s00075.all (checked 5 17 257) = true := by decide +kernel
theorem c00076 : s00076.all (checked 5 17 257) = true := by decide +kernel
theorem c00077 : s00077.all (checked 5 17 257) = true := by decide +kernel
theorem c00078 : s00078.all (checked 5 17 257) = true := by decide +kernel
theorem c00079 : s00079.all (checked 5 17 257) = true := by decide +kernel
theorem c00080 : s00080.all (checked 5 17 257) = true := by decide +kernel
theorem c00081 : s00081.all (checked 5 17 257) = true := by decide +kernel
theorem c00082 : s00082.all (checked 5 17 257) = true := by decide +kernel
theorem c00083 : s00083.all (checked 5 17 257) = true := by decide +kernel
theorem c00084 : s00084.all (checked 5 17 257) = true := by decide +kernel
theorem c00085 : s00085.all (checked 5 17 257) = true := by decide +kernel
theorem c00086 : s00086.all (checked 5 17 257) = true := by decide +kernel
theorem c00087 : s00087.all (checked 5 17 257) = true := by decide +kernel
theorem c00088 : s00088.all (checked 5 17 257) = true := by decide +kernel
theorem c00089 : s00089.all (checked 5 17 257) = true := by decide +kernel
theorem c00090 : s00090.all (checked 5 17 257) = true := by decide +kernel
theorem c00091 : s00091.all (checked 5 17 257) = true := by decide +kernel
theorem c00092 : s00092.all (checked 5 17 257) = true := by decide +kernel
theorem c00093 : s00093.all (checked 5 17 257) = true := by decide +kernel
theorem c00094 : s00094.all (checked 5 17 257) = true := by decide +kernel
theorem c00095 : s00095.all (checked 5 17 257) = true := by decide +kernel
theorem c00096 : s00096.all (checked 5 17 257) = true := by decide +kernel
theorem c00097 : s00097.all (checked 5 17 257) = true := by decide +kernel
theorem c00098 : s00098.all (checked 5 17 257) = true := by decide +kernel
theorem c00099 : s00099.all (checked 5 17 257) = true := by decide +kernel
theorem c00100 : s00100.all (checked 5 17 257) = true := by decide +kernel
theorem c00101 : s00101.all (checked 5 17 257) = true := by decide +kernel
theorem c00102 : s00102.all (checked 5 17 257) = true := by decide +kernel
theorem c00103 : s00103.all (checked 5 17 257) = true := by decide +kernel
theorem c00104 : s00104.all (checked 5 17 257) = true := by decide +kernel
theorem c00105 : s00105.all (checked 5 17 257) = true := by decide +kernel
theorem c00106 : s00106.all (checked 5 17 257) = true := by decide +kernel
theorem c00107 : s00107.all (checked 5 17 257) = true := by decide +kernel
theorem c00108 : s00108.all (checked 5 17 257) = true := by decide +kernel
theorem c00109 : s00109.all (checked 5 17 257) = true := by decide +kernel
theorem c00110 : s00110.all (checked 5 17 257) = true := by decide +kernel
theorem c00111 : s00111.all (checked 5 17 257) = true := by decide +kernel
theorem c00112 : s00112.all (checked 5 17 257) = true := by decide +kernel
theorem c00113 : s00113.all (checked 5 17 257) = true := by decide +kernel
theorem c00114 : s00114.all (checked 5 17 257) = true := by decide +kernel
theorem c00115 : s00115.all (checked 5 17 257) = true := by decide +kernel
theorem c00116 : s00116.all (checked 5 17 257) = true := by decide +kernel
theorem c00117 : s00117.all (checked 5 17 257) = true := by decide +kernel
theorem c00118 : s00118.all (checked 5 17 257) = true := by decide +kernel
theorem c00119 : s00119.all (checked 5 17 257) = true := by decide +kernel
theorem c00120 : s00120.all (checked 5 17 257) = true := by decide +kernel
theorem c00121 : s00121.all (checked 5 17 257) = true := by decide +kernel
theorem c00122 : s00122.all (checked 5 17 257) = true := by decide +kernel
theorem c00123 : s00123.all (checked 5 17 257) = true := by decide +kernel
theorem c00124 : s00124.all (checked 5 17 257) = true := by decide +kernel
theorem c00125 : s00125.all (checked 5 17 257) = true := by decide +kernel
theorem c00126 : s00126.all (checked 5 17 257) = true := by decide +kernel
theorem c00127 : s00127.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00128 : s00128.all (checked 5 17 257) = true := by decide +kernel
theorem c00129 : s00129.all (checked 5 17 257) = true := by decide +kernel
theorem c00130 : s00130.all (checked 5 17 257) = true := by decide +kernel
theorem c00131 : s00131.all (checked 5 17 257) = true := by decide +kernel
theorem c00132 : s00132.all (checked 5 17 257) = true := by decide +kernel
theorem c00133 : s00133.all (checked 5 17 257) = true := by decide +kernel
theorem c00134 : s00134.all (checked 5 17 257) = true := by decide +kernel
theorem c00135 : s00135.all (checked 5 17 257) = true := by decide +kernel
theorem c00136 : s00136.all (checked 5 17 257) = true := by decide +kernel
theorem c00137 : s00137.all (checked 5 17 257) = true := by decide +kernel
theorem c00138 : s00138.all (checked 5 17 257) = true := by decide +kernel
theorem c00139 : s00139.all (checked 5 17 257) = true := by decide +kernel
theorem c00140 : s00140.all (checked 5 17 257) = true := by decide +kernel
theorem c00141 : s00141.all (checked 5 17 257) = true := by decide +kernel
theorem c00142 : s00142.all (checked 5 17 257) = true := by decide +kernel
theorem c00143 : s00143.all (checked 5 17 257) = true := by decide +kernel
theorem c00144 : s00144.all (checked 5 17 257) = true := by decide +kernel
theorem c00145 : s00145.all (checked 5 17 257) = true := by decide +kernel
theorem c00146 : s00146.all (checked 5 17 257) = true := by decide +kernel
theorem c00147 : s00147.all (checked 5 17 257) = true := by decide +kernel
theorem c00148 : s00148.all (checked 5 17 257) = true := by decide +kernel
theorem c00149 : s00149.all (checked 5 17 257) = true := by decide +kernel
theorem c00150 : s00150.all (checked 5 17 257) = true := by decide +kernel
theorem c00151 : s00151.all (checked 5 17 257) = true := by decide +kernel
theorem c00152 : s00152.all (checked 5 17 257) = true := by decide +kernel
theorem c00153 : s00153.all (checked 5 17 257) = true := by decide +kernel
theorem c00154 : s00154.all (checked 5 17 257) = true := by decide +kernel
theorem c00155 : s00155.all (checked 5 17 257) = true := by decide +kernel
theorem c00156 : s00156.all (checked 5 17 257) = true := by decide +kernel
theorem c00157 : s00157.all (checked 5 17 257) = true := by decide +kernel
theorem c00158 : s00158.all (checked 5 17 257) = true := by decide +kernel
theorem c00159 : s00159.all (checked 5 17 257) = true := by decide +kernel
theorem c00160 : s00160.all (checked 5 17 257) = true := by decide +kernel
theorem c00161 : s00161.all (checked 5 17 257) = true := by decide +kernel
theorem c00162 : s00162.all (checked 5 17 257) = true := by decide +kernel
theorem c00163 : s00163.all (checked 5 17 257) = true := by decide +kernel
theorem c00164 : s00164.all (checked 5 17 257) = true := by decide +kernel
theorem c00165 : s00165.all (checked 5 17 257) = true := by decide +kernel
theorem c00166 : s00166.all (checked 5 17 257) = true := by decide +kernel
theorem c00167 : s00167.all (checked 5 17 257) = true := by decide +kernel
theorem c00168 : s00168.all (checked 5 17 257) = true := by decide +kernel
theorem c00169 : s00169.all (checked 5 17 257) = true := by decide +kernel
theorem c00170 : s00170.all (checked 5 17 257) = true := by decide +kernel
theorem c00171 : s00171.all (checked 5 17 257) = true := by decide +kernel
theorem c00172 : s00172.all (checked 5 17 257) = true := by decide +kernel
theorem c00173 : s00173.all (checked 5 17 257) = true := by decide +kernel
theorem c00174 : s00174.all (checked 5 17 257) = true := by decide +kernel
theorem c00175 : s00175.all (checked 5 17 257) = true := by decide +kernel
theorem c00176 : s00176.all (checked 5 17 257) = true := by decide +kernel
theorem c00177 : s00177.all (checked 5 17 257) = true := by decide +kernel
theorem c00178 : s00178.all (checked 5 17 257) = true := by decide +kernel
theorem c00179 : s00179.all (checked 5 17 257) = true := by decide +kernel
theorem c00180 : s00180.all (checked 5 17 257) = true := by decide +kernel
theorem c00181 : s00181.all (checked 5 17 257) = true := by decide +kernel
theorem c00182 : s00182.all (checked 5 17 257) = true := by decide +kernel
theorem c00183 : s00183.all (checked 5 17 257) = true := by decide +kernel
theorem c00184 : s00184.all (checked 5 17 257) = true := by decide +kernel
theorem c00185 : s00185.all (checked 5 17 257) = true := by decide +kernel
theorem c00186 : s00186.all (checked 5 17 257) = true := by decide +kernel
theorem c00187 : s00187.all (checked 5 17 257) = true := by decide +kernel
theorem c00188 : s00188.all (checked 5 17 257) = true := by decide +kernel
theorem c00189 : s00189.all (checked 5 17 257) = true := by decide +kernel
theorem c00190 : s00190.all (checked 5 17 257) = true := by decide +kernel
theorem c00191 : s00191.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00192 : s00192.all (checked 5 17 257) = true := by decide +kernel
theorem c00193 : s00193.all (checked 5 17 257) = true := by decide +kernel
theorem c00194 : s00194.all (checked 5 17 257) = true := by decide +kernel
theorem c00195 : s00195.all (checked 5 17 257) = true := by decide +kernel
theorem c00196 : s00196.all (checked 5 17 257) = true := by decide +kernel
theorem c00197 : s00197.all (checked 5 17 257) = true := by decide +kernel
theorem c00198 : s00198.all (checked 5 17 257) = true := by decide +kernel
theorem c00199 : s00199.all (checked 5 17 257) = true := by decide +kernel
theorem c00200 : s00200.all (checked 5 17 257) = true := by decide +kernel
theorem c00201 : s00201.all (checked 5 17 257) = true := by decide +kernel
theorem c00202 : s00202.all (checked 5 17 257) = true := by decide +kernel
theorem c00203 : s00203.all (checked 5 17 257) = true := by decide +kernel
theorem c00204 : s00204.all (checked 5 17 257) = true := by decide +kernel
theorem c00205 : s00205.all (checked 5 17 257) = true := by decide +kernel
theorem c00206 : s00206.all (checked 5 17 257) = true := by decide +kernel
theorem c00207 : s00207.all (checked 5 17 257) = true := by decide +kernel
theorem c00208 : s00208.all (checked 5 17 257) = true := by decide +kernel
theorem c00209 : s00209.all (checked 5 17 257) = true := by decide +kernel
theorem c00210 : s00210.all (checked 5 17 257) = true := by decide +kernel
theorem c00211 : s00211.all (checked 5 17 257) = true := by decide +kernel
theorem c00212 : s00212.all (checked 5 17 257) = true := by decide +kernel
theorem c00213 : s00213.all (checked 5 17 257) = true := by decide +kernel
theorem c00214 : s00214.all (checked 5 17 257) = true := by decide +kernel
theorem c00215 : s00215.all (checked 5 17 257) = true := by decide +kernel
theorem c00216 : s00216.all (checked 5 17 257) = true := by decide +kernel
theorem c00217 : s00217.all (checked 5 17 257) = true := by decide +kernel
theorem c00218 : s00218.all (checked 5 17 257) = true := by decide +kernel
theorem c00219 : s00219.all (checked 5 17 257) = true := by decide +kernel
theorem c00220 : s00220.all (checked 5 17 257) = true := by decide +kernel
theorem c00221 : s00221.all (checked 5 17 257) = true := by decide +kernel
theorem c00222 : s00222.all (checked 5 17 257) = true := by decide +kernel
theorem c00223 : s00223.all (checked 5 17 257) = true := by decide +kernel
theorem c00224 : s00224.all (checked 5 17 257) = true := by decide +kernel
theorem c00225 : s00225.all (checked 5 17 257) = true := by decide +kernel
theorem c00226 : s00226.all (checked 5 17 257) = true := by decide +kernel
theorem c00227 : s00227.all (checked 5 17 257) = true := by decide +kernel
theorem c00228 : s00228.all (checked 5 17 257) = true := by decide +kernel
theorem c00229 : s00229.all (checked 5 17 257) = true := by decide +kernel
theorem c00230 : s00230.all (checked 5 17 257) = true := by decide +kernel
theorem c00231 : s00231.all (checked 5 17 257) = true := by decide +kernel
theorem c00232 : s00232.all (checked 5 17 257) = true := by decide +kernel
theorem c00233 : s00233.all (checked 5 17 257) = true := by decide +kernel
theorem c00234 : s00234.all (checked 5 17 257) = true := by decide +kernel
theorem c00235 : s00235.all (checked 5 17 257) = true := by decide +kernel
theorem c00236 : s00236.all (checked 5 17 257) = true := by decide +kernel
theorem c00237 : s00237.all (checked 5 17 257) = true := by decide +kernel
theorem c00238 : s00238.all (checked 5 17 257) = true := by decide +kernel
theorem c00239 : s00239.all (checked 5 17 257) = true := by decide +kernel
theorem c00240 : s00240.all (checked 5 17 257) = true := by decide +kernel
theorem c00241 : s00241.all (checked 5 17 257) = true := by decide +kernel
theorem c00242 : s00242.all (checked 5 17 257) = true := by decide +kernel
theorem c00243 : s00243.all (checked 5 17 257) = true := by decide +kernel
theorem c00244 : s00244.all (checked 5 17 257) = true := by decide +kernel
theorem c00245 : s00245.all (checked 5 17 257) = true := by decide +kernel
theorem c00246 : s00246.all (checked 5 17 257) = true := by decide +kernel
theorem c00247 : s00247.all (checked 5 17 257) = true := by decide +kernel
theorem c00248 : s00248.all (checked 5 17 257) = true := by decide +kernel
theorem c00249 : s00249.all (checked 5 17 257) = true := by decide +kernel
theorem c00250 : s00250.all (checked 5 17 257) = true := by decide +kernel
theorem c00251 : s00251.all (checked 5 17 257) = true := by decide +kernel
theorem c00252 : s00252.all (checked 5 17 257) = true := by decide +kernel
theorem c00253 : s00253.all (checked 5 17 257) = true := by decide +kernel
theorem c00254 : s00254.all (checked 5 17 257) = true := by decide +kernel
theorem c00255 : s00255.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00256 : s00256.all (checked 5 17 257) = true := by decide +kernel
theorem c00257 : s00257.all (checked 5 17 257) = true := by decide +kernel
theorem c00258 : s00258.all (checked 5 17 257) = true := by decide +kernel
theorem c00259 : s00259.all (checked 5 17 257) = true := by decide +kernel
theorem c00260 : s00260.all (checked 5 17 257) = true := by decide +kernel
theorem c00261 : s00261.all (checked 5 17 257) = true := by decide +kernel
theorem c00262 : s00262.all (checked 5 17 257) = true := by decide +kernel
theorem c00263 : s00263.all (checked 5 17 257) = true := by decide +kernel
theorem c00264 : s00264.all (checked 5 17 257) = true := by decide +kernel
theorem c00265 : s00265.all (checked 5 17 257) = true := by decide +kernel
theorem c00266 : s00266.all (checked 5 17 257) = true := by decide +kernel
theorem c00267 : s00267.all (checked 5 17 257) = true := by decide +kernel
theorem c00268 : s00268.all (checked 5 17 257) = true := by decide +kernel
theorem c00269 : s00269.all (checked 5 17 257) = true := by decide +kernel
theorem c00270 : s00270.all (checked 5 17 257) = true := by decide +kernel
theorem c00271 : s00271.all (checked 5 17 257) = true := by decide +kernel
theorem c00272 : s00272.all (checked 5 17 257) = true := by decide +kernel
theorem c00273 : s00273.all (checked 5 17 257) = true := by decide +kernel
theorem c00274 : s00274.all (checked 5 17 257) = true := by decide +kernel
theorem c00275 : s00275.all (checked 5 17 257) = true := by decide +kernel
theorem c00276 : s00276.all (checked 5 17 257) = true := by decide +kernel
theorem c00277 : s00277.all (checked 5 17 257) = true := by decide +kernel
theorem c00278 : s00278.all (checked 5 17 257) = true := by decide +kernel
theorem c00279 : s00279.all (checked 5 17 257) = true := by decide +kernel
theorem c00280 : s00280.all (checked 5 17 257) = true := by decide +kernel
theorem c00281 : s00281.all (checked 5 17 257) = true := by decide +kernel
theorem c00282 : s00282.all (checked 5 17 257) = true := by decide +kernel
theorem c00283 : s00283.all (checked 5 17 257) = true := by decide +kernel
theorem c00284 : s00284.all (checked 5 17 257) = true := by decide +kernel
theorem c00285 : s00285.all (checked 5 17 257) = true := by decide +kernel
theorem c00286 : s00286.all (checked 5 17 257) = true := by decide +kernel
theorem c00287 : s00287.all (checked 5 17 257) = true := by decide +kernel
theorem c00288 : s00288.all (checked 5 17 257) = true := by decide +kernel
theorem c00289 : s00289.all (checked 5 17 257) = true := by decide +kernel
theorem c00290 : s00290.all (checked 5 17 257) = true := by decide +kernel
theorem c00291 : s00291.all (checked 5 17 257) = true := by decide +kernel
theorem c00292 : s00292.all (checked 5 17 257) = true := by decide +kernel
theorem c00293 : s00293.all (checked 5 17 257) = true := by decide +kernel
theorem c00294 : s00294.all (checked 5 17 257) = true := by decide +kernel
theorem c00295 : s00295.all (checked 5 17 257) = true := by decide +kernel
theorem c00296 : s00296.all (checked 5 17 257) = true := by decide +kernel
theorem c00297 : s00297.all (checked 5 17 257) = true := by decide +kernel
theorem c00298 : s00298.all (checked 5 17 257) = true := by decide +kernel
theorem c00299 : s00299.all (checked 5 17 257) = true := by decide +kernel
theorem c00300 : s00300.all (checked 5 17 257) = true := by decide +kernel
theorem c00301 : s00301.all (checked 5 17 257) = true := by decide +kernel
theorem c00302 : s00302.all (checked 5 17 257) = true := by decide +kernel
theorem c00303 : s00303.all (checked 5 17 257) = true := by decide +kernel
theorem c00304 : s00304.all (checked 5 17 257) = true := by decide +kernel
theorem c00305 : s00305.all (checked 5 17 257) = true := by decide +kernel
theorem c00306 : s00306.all (checked 5 17 257) = true := by decide +kernel
theorem c00307 : s00307.all (checked 5 17 257) = true := by decide +kernel
theorem c00308 : s00308.all (checked 5 17 257) = true := by decide +kernel
theorem c00309 : s00309.all (checked 5 17 257) = true := by decide +kernel
theorem c00310 : s00310.all (checked 5 17 257) = true := by decide +kernel
theorem c00311 : s00311.all (checked 5 17 257) = true := by decide +kernel
theorem c00312 : s00312.all (checked 5 17 257) = true := by decide +kernel
theorem c00313 : s00313.all (checked 5 17 257) = true := by decide +kernel
theorem c00314 : s00314.all (checked 5 17 257) = true := by decide +kernel
theorem c00315 : s00315.all (checked 5 17 257) = true := by decide +kernel
theorem c00316 : s00316.all (checked 5 17 257) = true := by decide +kernel
theorem c00317 : s00317.all (checked 5 17 257) = true := by decide +kernel
theorem c00318 : s00318.all (checked 5 17 257) = true := by decide +kernel
theorem c00319 : s00319.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00320 : s00320.all (checked 5 17 257) = true := by decide +kernel
theorem c00321 : s00321.all (checked 5 17 257) = true := by decide +kernel
theorem c00322 : s00322.all (checked 5 17 257) = true := by decide +kernel
theorem c00323 : s00323.all (checked 5 17 257) = true := by decide +kernel
theorem c00324 : s00324.all (checked 5 17 257) = true := by decide +kernel
theorem c00325 : s00325.all (checked 5 17 257) = true := by decide +kernel
theorem c00326 : s00326.all (checked 5 17 257) = true := by decide +kernel
theorem c00327 : s00327.all (checked 5 17 257) = true := by decide +kernel
theorem c00328 : s00328.all (checked 5 17 257) = true := by decide +kernel
theorem c00329 : s00329.all (checked 5 17 257) = true := by decide +kernel
theorem c00330 : s00330.all (checked 5 17 257) = true := by decide +kernel
theorem c00331 : s00331.all (checked 5 17 257) = true := by decide +kernel
theorem c00332 : s00332.all (checked 5 17 257) = true := by decide +kernel
theorem c00333 : s00333.all (checked 5 17 257) = true := by decide +kernel
theorem c00334 : s00334.all (checked 5 17 257) = true := by decide +kernel
theorem c00335 : s00335.all (checked 5 17 257) = true := by decide +kernel
theorem c00336 : s00336.all (checked 5 17 257) = true := by decide +kernel
theorem c00337 : s00337.all (checked 5 17 257) = true := by decide +kernel
theorem c00338 : s00338.all (checked 5 17 257) = true := by decide +kernel
theorem c00339 : s00339.all (checked 5 17 257) = true := by decide +kernel
theorem c00340 : s00340.all (checked 5 17 257) = true := by decide +kernel
theorem c00341 : s00341.all (checked 5 17 257) = true := by decide +kernel
theorem c00342 : s00342.all (checked 5 17 257) = true := by decide +kernel
theorem c00343 : s00343.all (checked 5 17 257) = true := by decide +kernel
theorem c00344 : s00344.all (checked 5 17 257) = true := by decide +kernel
theorem c00345 : s00345.all (checked 5 17 257) = true := by decide +kernel
theorem c00346 : s00346.all (checked 5 17 257) = true := by decide +kernel
theorem c00347 : s00347.all (checked 5 17 257) = true := by decide +kernel
theorem c00348 : s00348.all (checked 5 17 257) = true := by decide +kernel
theorem c00349 : s00349.all (checked 5 17 257) = true := by decide +kernel
theorem c00350 : s00350.all (checked 5 17 257) = true := by decide +kernel
theorem c00351 : s00351.all (checked 5 17 257) = true := by decide +kernel
theorem c00352 : s00352.all (checked 5 17 257) = true := by decide +kernel
theorem c00353 : s00353.all (checked 5 17 257) = true := by decide +kernel
theorem c00354 : s00354.all (checked 5 17 257) = true := by decide +kernel
theorem c00355 : s00355.all (checked 5 17 257) = true := by decide +kernel
theorem c00356 : s00356.all (checked 5 17 257) = true := by decide +kernel
theorem c00357 : s00357.all (checked 5 17 257) = true := by decide +kernel
theorem c00358 : s00358.all (checked 5 17 257) = true := by decide +kernel
theorem c00359 : s00359.all (checked 5 17 257) = true := by decide +kernel
theorem c00360 : s00360.all (checked 5 17 257) = true := by decide +kernel
theorem c00361 : s00361.all (checked 5 17 257) = true := by decide +kernel
theorem c00362 : s00362.all (checked 5 17 257) = true := by decide +kernel
theorem c00363 : s00363.all (checked 5 17 257) = true := by decide +kernel
theorem c00364 : s00364.all (checked 5 17 257) = true := by decide +kernel
theorem c00365 : s00365.all (checked 5 17 257) = true := by decide +kernel
theorem c00366 : s00366.all (checked 5 17 257) = true := by decide +kernel
theorem c00367 : s00367.all (checked 5 17 257) = true := by decide +kernel
theorem c00368 : s00368.all (checked 5 17 257) = true := by decide +kernel
theorem c00369 : s00369.all (checked 5 17 257) = true := by decide +kernel
theorem c00370 : s00370.all (checked 5 17 257) = true := by decide +kernel
theorem c00371 : s00371.all (checked 5 17 257) = true := by decide +kernel
theorem c00372 : s00372.all (checked 5 17 257) = true := by decide +kernel
theorem c00373 : s00373.all (checked 5 17 257) = true := by decide +kernel
theorem c00374 : s00374.all (checked 5 17 257) = true := by decide +kernel
theorem c00375 : s00375.all (checked 5 17 257) = true := by decide +kernel
theorem c00376 : s00376.all (checked 5 17 257) = true := by decide +kernel
theorem c00377 : s00377.all (checked 5 17 257) = true := by decide +kernel
theorem c00378 : s00378.all (checked 5 17 257) = true := by decide +kernel
theorem c00379 : s00379.all (checked 5 17 257) = true := by decide +kernel
theorem c00380 : s00380.all (checked 5 17 257) = true := by decide +kernel
theorem c00381 : s00381.all (checked 5 17 257) = true := by decide +kernel
theorem c00382 : s00382.all (checked 5 17 257) = true := by decide +kernel
theorem c00383 : s00383.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00384 : s00384.all (checked 5 17 257) = true := by decide +kernel
theorem c00385 : s00385.all (checked 5 17 257) = true := by decide +kernel
theorem c00386 : s00386.all (checked 5 17 257) = true := by decide +kernel
theorem c00387 : s00387.all (checked 5 17 257) = true := by decide +kernel
theorem c00388 : s00388.all (checked 5 17 257) = true := by decide +kernel
theorem c00389 : s00389.all (checked 5 17 257) = true := by decide +kernel
theorem c00390 : s00390.all (checked 5 17 257) = true := by decide +kernel
theorem c00391 : s00391.all (checked 5 17 257) = true := by decide +kernel
theorem c00392 : s00392.all (checked 5 17 257) = true := by decide +kernel
theorem c00393 : s00393.all (checked 5 17 257) = true := by decide +kernel
theorem c00394 : s00394.all (checked 5 17 257) = true := by decide +kernel
theorem c00395 : s00395.all (checked 5 17 257) = true := by decide +kernel
theorem c00396 : s00396.all (checked 5 17 257) = true := by decide +kernel
theorem c00397 : s00397.all (checked 5 17 257) = true := by decide +kernel
theorem c00398 : s00398.all (checked 5 17 257) = true := by decide +kernel
theorem c00399 : s00399.all (checked 5 17 257) = true := by decide +kernel
theorem c00400 : s00400.all (checked 5 17 257) = true := by decide +kernel
theorem c00401 : s00401.all (checked 5 17 257) = true := by decide +kernel
theorem c00402 : s00402.all (checked 5 17 257) = true := by decide +kernel
theorem c00403 : s00403.all (checked 5 17 257) = true := by decide +kernel
theorem c00404 : s00404.all (checked 5 17 257) = true := by decide +kernel
theorem c00405 : s00405.all (checked 5 17 257) = true := by decide +kernel
theorem c00406 : s00406.all (checked 5 17 257) = true := by decide +kernel
theorem c00407 : s00407.all (checked 5 17 257) = true := by decide +kernel
theorem c00408 : s00408.all (checked 5 17 257) = true := by decide +kernel
theorem c00409 : s00409.all (checked 5 17 257) = true := by decide +kernel
theorem c00410 : s00410.all (checked 5 17 257) = true := by decide +kernel
theorem c00411 : s00411.all (checked 5 17 257) = true := by decide +kernel
theorem c00412 : s00412.all (checked 5 17 257) = true := by decide +kernel
theorem c00413 : s00413.all (checked 5 17 257) = true := by decide +kernel
theorem c00414 : s00414.all (checked 5 17 257) = true := by decide +kernel
theorem c00415 : s00415.all (checked 5 17 257) = true := by decide +kernel
theorem c00416 : s00416.all (checked 5 17 257) = true := by decide +kernel
theorem c00417 : s00417.all (checked 5 17 257) = true := by decide +kernel
theorem c00418 : s00418.all (checked 5 17 257) = true := by decide +kernel
theorem c00419 : s00419.all (checked 5 17 257) = true := by decide +kernel
theorem c00420 : s00420.all (checked 5 17 257) = true := by decide +kernel
theorem c00421 : s00421.all (checked 5 17 257) = true := by decide +kernel
theorem c00422 : s00422.all (checked 5 17 257) = true := by decide +kernel
theorem c00423 : s00423.all (checked 5 17 257) = true := by decide +kernel
theorem c00424 : s00424.all (checked 5 17 257) = true := by decide +kernel
theorem c00425 : s00425.all (checked 5 17 257) = true := by decide +kernel
theorem c00426 : s00426.all (checked 5 17 257) = true := by decide +kernel
theorem c00427 : s00427.all (checked 5 17 257) = true := by decide +kernel
theorem c00428 : s00428.all (checked 5 17 257) = true := by decide +kernel
theorem c00429 : s00429.all (checked 5 17 257) = true := by decide +kernel
theorem c00430 : s00430.all (checked 5 17 257) = true := by decide +kernel
theorem c00431 : s00431.all (checked 5 17 257) = true := by decide +kernel
theorem c00432 : s00432.all (checked 5 17 257) = true := by decide +kernel
theorem c00433 : s00433.all (checked 5 17 257) = true := by decide +kernel
theorem c00434 : s00434.all (checked 5 17 257) = true := by decide +kernel
theorem c00435 : s00435.all (checked 5 17 257) = true := by decide +kernel
theorem c00436 : s00436.all (checked 5 17 257) = true := by decide +kernel
theorem c00437 : s00437.all (checked 5 17 257) = true := by decide +kernel
theorem c00438 : s00438.all (checked 5 17 257) = true := by decide +kernel
theorem c00439 : s00439.all (checked 5 17 257) = true := by decide +kernel
theorem c00440 : s00440.all (checked 5 17 257) = true := by decide +kernel
theorem c00441 : s00441.all (checked 5 17 257) = true := by decide +kernel
theorem c00442 : s00442.all (checked 5 17 257) = true := by decide +kernel
theorem c00443 : s00443.all (checked 5 17 257) = true := by decide +kernel
theorem c00444 : s00444.all (checked 5 17 257) = true := by decide +kernel
theorem c00445 : s00445.all (checked 5 17 257) = true := by decide +kernel
theorem c00446 : s00446.all (checked 5 17 257) = true := by decide +kernel
theorem c00447 : s00447.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00448 : s00448.all (checked 5 17 257) = true := by decide +kernel
theorem c00449 : s00449.all (checked 5 17 257) = true := by decide +kernel
theorem c00450 : s00450.all (checked 5 17 257) = true := by decide +kernel
theorem c00451 : s00451.all (checked 5 17 257) = true := by decide +kernel
theorem c00452 : s00452.all (checked 5 17 257) = true := by decide +kernel
theorem c00453 : s00453.all (checked 5 17 257) = true := by decide +kernel
theorem c00454 : s00454.all (checked 5 17 257) = true := by decide +kernel
theorem c00455 : s00455.all (checked 5 17 257) = true := by decide +kernel
theorem c00456 : s00456.all (checked 5 17 257) = true := by decide +kernel
theorem c00457 : s00457.all (checked 5 17 257) = true := by decide +kernel
theorem c00458 : s00458.all (checked 5 17 257) = true := by decide +kernel
theorem c00459 : s00459.all (checked 5 17 257) = true := by decide +kernel
theorem c00460 : s00460.all (checked 5 17 257) = true := by decide +kernel
theorem c00461 : s00461.all (checked 5 17 257) = true := by decide +kernel
theorem c00462 : s00462.all (checked 5 17 257) = true := by decide +kernel
theorem c00463 : s00463.all (checked 5 17 257) = true := by decide +kernel
theorem c00464 : s00464.all (checked 5 17 257) = true := by decide +kernel
theorem c00465 : s00465.all (checked 5 17 257) = true := by decide +kernel
theorem c00466 : s00466.all (checked 5 17 257) = true := by decide +kernel
theorem c00467 : s00467.all (checked 5 17 257) = true := by decide +kernel
theorem c00468 : s00468.all (checked 5 17 257) = true := by decide +kernel
theorem c00469 : s00469.all (checked 5 17 257) = true := by decide +kernel
theorem c00470 : s00470.all (checked 5 17 257) = true := by decide +kernel
theorem c00471 : s00471.all (checked 5 17 257) = true := by decide +kernel
theorem c00472 : s00472.all (checked 5 17 257) = true := by decide +kernel
theorem c00473 : s00473.all (checked 5 17 257) = true := by decide +kernel
theorem c00474 : s00474.all (checked 5 17 257) = true := by decide +kernel
theorem c00475 : s00475.all (checked 5 17 257) = true := by decide +kernel
theorem c00476 : s00476.all (checked 5 17 257) = true := by decide +kernel
theorem c00477 : s00477.all (checked 5 17 257) = true := by decide +kernel
theorem c00478 : s00478.all (checked 5 17 257) = true := by decide +kernel
theorem c00479 : s00479.all (checked 5 17 257) = true := by decide +kernel
theorem c00480 : s00480.all (checked 5 17 257) = true := by decide +kernel
theorem c00481 : s00481.all (checked 5 17 257) = true := by decide +kernel
theorem c00482 : s00482.all (checked 5 17 257) = true := by decide +kernel
theorem c00483 : s00483.all (checked 5 17 257) = true := by decide +kernel
theorem c00484 : s00484.all (checked 5 17 257) = true := by decide +kernel
theorem c00485 : s00485.all (checked 5 17 257) = true := by decide +kernel
theorem c00486 : s00486.all (checked 5 17 257) = true := by decide +kernel
theorem c00487 : s00487.all (checked 5 17 257) = true := by decide +kernel
theorem c00488 : s00488.all (checked 5 17 257) = true := by decide +kernel
theorem c00489 : s00489.all (checked 5 17 257) = true := by decide +kernel
theorem c00490 : s00490.all (checked 5 17 257) = true := by decide +kernel
theorem c00491 : s00491.all (checked 5 17 257) = true := by decide +kernel
theorem c00492 : s00492.all (checked 5 17 257) = true := by decide +kernel
theorem c00493 : s00493.all (checked 5 17 257) = true := by decide +kernel
theorem c00494 : s00494.all (checked 5 17 257) = true := by decide +kernel
theorem c00495 : s00495.all (checked 5 17 257) = true := by decide +kernel
theorem c00496 : s00496.all (checked 5 17 257) = true := by decide +kernel
theorem c00497 : s00497.all (checked 5 17 257) = true := by decide +kernel
theorem c00498 : s00498.all (checked 5 17 257) = true := by decide +kernel
theorem c00499 : s00499.all (checked 5 17 257) = true := by decide +kernel
theorem c00500 : s00500.all (checked 5 17 257) = true := by decide +kernel
theorem c00501 : s00501.all (checked 5 17 257) = true := by decide +kernel
theorem c00502 : s00502.all (checked 5 17 257) = true := by decide +kernel
theorem c00503 : s00503.all (checked 5 17 257) = true := by decide +kernel
theorem c00504 : s00504.all (checked 5 17 257) = true := by decide +kernel
theorem c00505 : s00505.all (checked 5 17 257) = true := by decide +kernel
theorem c00506 : s00506.all (checked 5 17 257) = true := by decide +kernel
theorem c00507 : s00507.all (checked 5 17 257) = true := by decide +kernel
theorem c00508 : s00508.all (checked 5 17 257) = true := by decide +kernel
theorem c00509 : s00509.all (checked 5 17 257) = true := by decide +kernel
theorem c00510 : s00510.all (checked 5 17 257) = true := by decide +kernel
theorem c00511 : s00511.all (checked 5 17 257) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g000 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,257,(span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00000 SevenCheckedRows.c00000) (span_leaf SevenPrefixBounds.e00001 SevenCheckedRows.c00001)) (span_join (span_leaf SevenPrefixBounds.e00002 SevenCheckedRows.c00002) (span_leaf SevenPrefixBounds.e00003 SevenCheckedRows.c00003))) (span_join (span_join (span_leaf SevenPrefixBounds.e00004 SevenCheckedRows.c00004) (span_leaf SevenPrefixBounds.e00005 SevenCheckedRows.c00005)) (span_join (span_leaf SevenPrefixBounds.e00006 SevenCheckedRows.c00006) (span_leaf SevenPrefixBounds.e00007 SevenCheckedRows.c00007)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00008 SevenCheckedRows.c00008) (span_leaf SevenPrefixBounds.e00009 SevenCheckedRows.c00009)) (span_join (span_leaf SevenPrefixBounds.e00010 SevenCheckedRows.c00010) (span_leaf SevenPrefixBounds.e00011 SevenCheckedRows.c00011))) (span_join (span_join (span_leaf SevenPrefixBounds.e00012 SevenCheckedRows.c00012) (span_leaf SevenPrefixBounds.e00013 SevenCheckedRows.c00013)) (span_join (span_leaf SevenPrefixBounds.e00014 SevenCheckedRows.c00014) (span_leaf SevenPrefixBounds.e00015 SevenCheckedRows.c00015))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00016 SevenCheckedRows.c00016) (span_leaf SevenPrefixBounds.e00017 SevenCheckedRows.c00017)) (span_join (span_leaf SevenPrefixBounds.e00018 SevenCheckedRows.c00018) (span_leaf SevenPrefixBounds.e00019 SevenCheckedRows.c00019))) (span_join (span_join (span_leaf SevenPrefixBounds.e00020 SevenCheckedRows.c00020) (span_leaf SevenPrefixBounds.e00021 SevenCheckedRows.c00021)) (span_join (span_leaf SevenPrefixBounds.e00022 SevenCheckedRows.c00022) (span_leaf SevenPrefixBounds.e00023 SevenCheckedRows.c00023)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00024 SevenCheckedRows.c00024) (span_leaf SevenPrefixBounds.e00025 SevenCheckedRows.c00025)) (span_join (span_leaf SevenPrefixBounds.e00026 SevenCheckedRows.c00026) (span_leaf SevenPrefixBounds.e00027 SevenCheckedRows.c00027))) (span_join (span_join (span_leaf SevenPrefixBounds.e00028 SevenCheckedRows.c00028) (span_leaf SevenPrefixBounds.e00029 SevenCheckedRows.c00029)) (span_join (span_leaf SevenPrefixBounds.e00030 SevenCheckedRows.c00030) (span_leaf SevenPrefixBounds.e00031 SevenCheckedRows.c00031)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00032 SevenCheckedRows.c00032) (span_leaf SevenPrefixBounds.e00033 SevenCheckedRows.c00033)) (span_join (span_leaf SevenPrefixBounds.e00034 SevenCheckedRows.c00034) (span_leaf SevenPrefixBounds.e00035 SevenCheckedRows.c00035))) (span_join (span_join (span_leaf SevenPrefixBounds.e00036 SevenCheckedRows.c00036) (span_leaf SevenPrefixBounds.e00037 SevenCheckedRows.c00037)) (span_join (span_leaf SevenPrefixBounds.e00038 SevenCheckedRows.c00038) (span_leaf SevenPrefixBounds.e00039 SevenCheckedRows.c00039)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00040 SevenCheckedRows.c00040) (span_leaf SevenPrefixBounds.e00041 SevenCheckedRows.c00041)) (span_join (span_leaf SevenPrefixBounds.e00042 SevenCheckedRows.c00042) (span_leaf SevenPrefixBounds.e00043 SevenCheckedRows.c00043))) (span_join (span_join (span_leaf SevenPrefixBounds.e00044 SevenCheckedRows.c00044) (span_leaf SevenPrefixBounds.e00045 SevenCheckedRows.c00045)) (span_join (span_leaf SevenPrefixBounds.e00046 SevenCheckedRows.c00046) (span_leaf SevenPrefixBounds.e00047 SevenCheckedRows.c00047))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00048 SevenCheckedRows.c00048) (span_leaf SevenPrefixBounds.e00049 SevenCheckedRows.c00049)) (span_join (span_leaf SevenPrefixBounds.e00050 SevenCheckedRows.c00050) (span_leaf SevenPrefixBounds.e00051 SevenCheckedRows.c00051))) (span_join (span_join (span_leaf SevenPrefixBounds.e00052 SevenCheckedRows.c00052) (span_leaf SevenPrefixBounds.e00053 SevenCheckedRows.c00053)) (span_join (span_leaf SevenPrefixBounds.e00054 SevenCheckedRows.c00054) (span_leaf SevenPrefixBounds.e00055 SevenCheckedRows.c00055)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00056 SevenCheckedRows.c00056) (span_leaf SevenPrefixBounds.e00057 SevenCheckedRows.c00057)) (span_join (span_leaf SevenPrefixBounds.e00058 SevenCheckedRows.c00058) (span_leaf SevenPrefixBounds.e00059 SevenCheckedRows.c00059))) (span_join (span_join (span_leaf SevenPrefixBounds.e00060 SevenCheckedRows.c00060) (span_leaf SevenPrefixBounds.e00061 SevenCheckedRows.c00061)) (span_join (span_leaf SevenPrefixBounds.e00062 SevenCheckedRows.c00062) (span_leaf SevenPrefixBounds.e00063 SevenCheckedRows.c00063))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00064 SevenCheckedRows.c00064) (span_leaf SevenPrefixBounds.e00065 SevenCheckedRows.c00065)) (span_join (span_leaf SevenPrefixBounds.e00066 SevenCheckedRows.c00066) (span_leaf SevenPrefixBounds.e00067 SevenCheckedRows.c00067))) (span_join (span_join (span_leaf SevenPrefixBounds.e00068 SevenCheckedRows.c00068) (span_leaf SevenPrefixBounds.e00069 SevenCheckedRows.c00069)) (span_join (span_leaf SevenPrefixBounds.e00070 SevenCheckedRows.c00070) (span_leaf SevenPrefixBounds.e00071 SevenCheckedRows.c00071)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00072 SevenCheckedRows.c00072) (span_leaf SevenPrefixBounds.e00073 SevenCheckedRows.c00073)) (span_join (span_leaf SevenPrefixBounds.e00074 SevenCheckedRows.c00074) (span_leaf SevenPrefixBounds.e00075 SevenCheckedRows.c00075))) (span_join (span_join (span_leaf SevenPrefixBounds.e00076 SevenCheckedRows.c00076) (span_leaf SevenPrefixBounds.e00077 SevenCheckedRows.c00077)) (span_join (span_leaf SevenPrefixBounds.e00078 SevenCheckedRows.c00078) (span_leaf SevenPrefixBounds.e00079 SevenCheckedRows.c00079))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00080 SevenCheckedRows.c00080) (span_leaf SevenPrefixBounds.e00081 SevenCheckedRows.c00081)) (span_join (span_leaf SevenPrefixBounds.e00082 SevenCheckedRows.c00082) (span_leaf SevenPrefixBounds.e00083 SevenCheckedRows.c00083))) (span_join (span_join (span_leaf SevenPrefixBounds.e00084 SevenCheckedRows.c00084) (span_leaf SevenPrefixBounds.e00085 SevenCheckedRows.c00085)) (span_join (span_leaf SevenPrefixBounds.e00086 SevenCheckedRows.c00086) (span_leaf SevenPrefixBounds.e00087 SevenCheckedRows.c00087)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00088 SevenCheckedRows.c00088) (span_leaf SevenPrefixBounds.e00089 SevenCheckedRows.c00089)) (span_join (span_leaf SevenPrefixBounds.e00090 SevenCheckedRows.c00090) (span_leaf SevenPrefixBounds.e00091 SevenCheckedRows.c00091))) (span_join (span_join (span_leaf SevenPrefixBounds.e00092 SevenCheckedRows.c00092) (span_leaf SevenPrefixBounds.e00093 SevenCheckedRows.c00093)) (span_join (span_leaf SevenPrefixBounds.e00094 SevenCheckedRows.c00094) (span_leaf SevenPrefixBounds.e00095 SevenCheckedRows.c00095)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00096 SevenCheckedRows.c00096) (span_leaf SevenPrefixBounds.e00097 SevenCheckedRows.c00097)) (span_join (span_leaf SevenPrefixBounds.e00098 SevenCheckedRows.c00098) (span_leaf SevenPrefixBounds.e00099 SevenCheckedRows.c00099))) (span_join (span_join (span_leaf SevenPrefixBounds.e00100 SevenCheckedRows.c00100) (span_leaf SevenPrefixBounds.e00101 SevenCheckedRows.c00101)) (span_join (span_leaf SevenPrefixBounds.e00102 SevenCheckedRows.c00102) (span_leaf SevenPrefixBounds.e00103 SevenCheckedRows.c00103)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00104 SevenCheckedRows.c00104) (span_leaf SevenPrefixBounds.e00105 SevenCheckedRows.c00105)) (span_join (span_leaf SevenPrefixBounds.e00106 SevenCheckedRows.c00106) (span_leaf SevenPrefixBounds.e00107 SevenCheckedRows.c00107))) (span_join (span_join (span_leaf SevenPrefixBounds.e00108 SevenCheckedRows.c00108) (span_leaf SevenPrefixBounds.e00109 SevenCheckedRows.c00109)) (span_join (span_leaf SevenPrefixBounds.e00110 SevenCheckedRows.c00110) (span_leaf SevenPrefixBounds.e00111 SevenCheckedRows.c00111))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00112 SevenCheckedRows.c00112) (span_leaf SevenPrefixBounds.e00113 SevenCheckedRows.c00113)) (span_join (span_leaf SevenPrefixBounds.e00114 SevenCheckedRows.c00114) (span_leaf SevenPrefixBounds.e00115 SevenCheckedRows.c00115))) (span_join (span_join (span_leaf SevenPrefixBounds.e00116 SevenCheckedRows.c00116) (span_leaf SevenPrefixBounds.e00117 SevenCheckedRows.c00117)) (span_join (span_leaf SevenPrefixBounds.e00118 SevenCheckedRows.c00118) (span_leaf SevenPrefixBounds.e00119 SevenCheckedRows.c00119)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00120 SevenCheckedRows.c00120) (span_leaf SevenPrefixBounds.e00121 SevenCheckedRows.c00121)) (span_join (span_leaf SevenPrefixBounds.e00122 SevenCheckedRows.c00122) (span_leaf SevenPrefixBounds.e00123 SevenCheckedRows.c00123))) (span_join (span_join (span_leaf SevenPrefixBounds.e00124 SevenCheckedRows.c00124) (span_leaf SevenPrefixBounds.e00125 SevenCheckedRows.c00125)) (span_join (span_leaf SevenPrefixBounds.e00126 SevenCheckedRows.c00126) (span_leaf SevenPrefixBounds.e00127 SevenCheckedRows.c00127)))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00128 SevenCheckedRows.c00128) (span_leaf SevenPrefixBounds.e00129 SevenCheckedRows.c00129)) (span_join (span_leaf SevenPrefixBounds.e00130 SevenCheckedRows.c00130) (span_leaf SevenPrefixBounds.e00131 SevenCheckedRows.c00131))) (span_join (span_join (span_leaf SevenPrefixBounds.e00132 SevenCheckedRows.c00132) (span_leaf SevenPrefixBounds.e00133 SevenCheckedRows.c00133)) (span_join (span_leaf SevenPrefixBounds.e00134 SevenCheckedRows.c00134) (span_leaf SevenPrefixBounds.e00135 SevenCheckedRows.c00135)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00136 SevenCheckedRows.c00136) (span_leaf SevenPrefixBounds.e00137 SevenCheckedRows.c00137)) (span_join (span_leaf SevenPrefixBounds.e00138 SevenCheckedRows.c00138) (span_leaf SevenPrefixBounds.e00139 SevenCheckedRows.c00139))) (span_join (span_join (span_leaf SevenPrefixBounds.e00140 SevenCheckedRows.c00140) (span_leaf SevenPrefixBounds.e00141 SevenCheckedRows.c00141)) (span_join (span_leaf SevenPrefixBounds.e00142 SevenCheckedRows.c00142) (span_leaf SevenPrefixBounds.e00143 SevenCheckedRows.c00143))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00144 SevenCheckedRows.c00144) (span_leaf SevenPrefixBounds.e00145 SevenCheckedRows.c00145)) (span_join (span_leaf SevenPrefixBounds.e00146 SevenCheckedRows.c00146) (span_leaf SevenPrefixBounds.e00147 SevenCheckedRows.c00147))) (span_join (span_join (span_leaf SevenPrefixBounds.e00148 SevenCheckedRows.c00148) (span_leaf SevenPrefixBounds.e00149 SevenCheckedRows.c00149)) (span_join (span_leaf SevenPrefixBounds.e00150 SevenCheckedRows.c00150) (span_leaf SevenPrefixBounds.e00151 SevenCheckedRows.c00151)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00152 SevenCheckedRows.c00152) (span_leaf SevenPrefixBounds.e00153 SevenCheckedRows.c00153)) (span_join (span_leaf SevenPrefixBounds.e00154 SevenCheckedRows.c00154) (span_leaf SevenPrefixBounds.e00155 SevenCheckedRows.c00155))) (span_join (span_join (span_leaf SevenPrefixBounds.e00156 SevenCheckedRows.c00156) (span_leaf SevenPrefixBounds.e00157 SevenCheckedRows.c00157)) (span_join (span_leaf SevenPrefixBounds.e00158 SevenCheckedRows.c00158) (span_leaf SevenPrefixBounds.e00159 SevenCheckedRows.c00159)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00160 SevenCheckedRows.c00160) (span_leaf SevenPrefixBounds.e00161 SevenCheckedRows.c00161)) (span_join (span_leaf SevenPrefixBounds.e00162 SevenCheckedRows.c00162) (span_leaf SevenPrefixBounds.e00163 SevenCheckedRows.c00163))) (span_join (span_join (span_leaf SevenPrefixBounds.e00164 SevenCheckedRows.c00164) (span_leaf SevenPrefixBounds.e00165 SevenCheckedRows.c00165)) (span_join (span_leaf SevenPrefixBounds.e00166 SevenCheckedRows.c00166) (span_leaf SevenPrefixBounds.e00167 SevenCheckedRows.c00167)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00168 SevenCheckedRows.c00168) (span_leaf SevenPrefixBounds.e00169 SevenCheckedRows.c00169)) (span_join (span_leaf SevenPrefixBounds.e00170 SevenCheckedRows.c00170) (span_leaf SevenPrefixBounds.e00171 SevenCheckedRows.c00171))) (span_join (span_join (span_leaf SevenPrefixBounds.e00172 SevenCheckedRows.c00172) (span_leaf SevenPrefixBounds.e00173 SevenCheckedRows.c00173)) (span_join (span_leaf SevenPrefixBounds.e00174 SevenCheckedRows.c00174) (span_leaf SevenPrefixBounds.e00175 SevenCheckedRows.c00175))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00176 SevenCheckedRows.c00176) (span_leaf SevenPrefixBounds.e00177 SevenCheckedRows.c00177)) (span_join (span_leaf SevenPrefixBounds.e00178 SevenCheckedRows.c00178) (span_leaf SevenPrefixBounds.e00179 SevenCheckedRows.c00179))) (span_join (span_join (span_leaf SevenPrefixBounds.e00180 SevenCheckedRows.c00180) (span_leaf SevenPrefixBounds.e00181 SevenCheckedRows.c00181)) (span_join (span_leaf SevenPrefixBounds.e00182 SevenCheckedRows.c00182) (span_leaf SevenPrefixBounds.e00183 SevenCheckedRows.c00183)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00184 SevenCheckedRows.c00184) (span_leaf SevenPrefixBounds.e00185 SevenCheckedRows.c00185)) (span_join (span_leaf SevenPrefixBounds.e00186 SevenCheckedRows.c00186) (span_leaf SevenPrefixBounds.e00187 SevenCheckedRows.c00187))) (span_join (span_join (span_leaf SevenPrefixBounds.e00188 SevenCheckedRows.c00188) (span_leaf SevenPrefixBounds.e00189 SevenCheckedRows.c00189)) (span_join (span_leaf SevenPrefixBounds.e00190 SevenCheckedRows.c00190) (span_leaf SevenPrefixBounds.e00191 SevenCheckedRows.c00191))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00192 SevenCheckedRows.c00192) (span_leaf SevenPrefixBounds.e00193 SevenCheckedRows.c00193)) (span_join (span_leaf SevenPrefixBounds.e00194 SevenCheckedRows.c00194) (span_leaf SevenPrefixBounds.e00195 SevenCheckedRows.c00195))) (span_join (span_join (span_leaf SevenPrefixBounds.e00196 SevenCheckedRows.c00196) (span_leaf SevenPrefixBounds.e00197 SevenCheckedRows.c00197)) (span_join (span_leaf SevenPrefixBounds.e00198 SevenCheckedRows.c00198) (span_leaf SevenPrefixBounds.e00199 SevenCheckedRows.c00199)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00200 SevenCheckedRows.c00200) (span_leaf SevenPrefixBounds.e00201 SevenCheckedRows.c00201)) (span_join (span_leaf SevenPrefixBounds.e00202 SevenCheckedRows.c00202) (span_leaf SevenPrefixBounds.e00203 SevenCheckedRows.c00203))) (span_join (span_join (span_leaf SevenPrefixBounds.e00204 SevenCheckedRows.c00204) (span_leaf SevenPrefixBounds.e00205 SevenCheckedRows.c00205)) (span_join (span_leaf SevenPrefixBounds.e00206 SevenCheckedRows.c00206) (span_leaf SevenPrefixBounds.e00207 SevenCheckedRows.c00207))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00208 SevenCheckedRows.c00208) (span_leaf SevenPrefixBounds.e00209 SevenCheckedRows.c00209)) (span_join (span_leaf SevenPrefixBounds.e00210 SevenCheckedRows.c00210) (span_leaf SevenPrefixBounds.e00211 SevenCheckedRows.c00211))) (span_join (span_join (span_leaf SevenPrefixBounds.e00212 SevenCheckedRows.c00212) (span_leaf SevenPrefixBounds.e00213 SevenCheckedRows.c00213)) (span_join (span_leaf SevenPrefixBounds.e00214 SevenCheckedRows.c00214) (span_leaf SevenPrefixBounds.e00215 SevenCheckedRows.c00215)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00216 SevenCheckedRows.c00216) (span_leaf SevenPrefixBounds.e00217 SevenCheckedRows.c00217)) (span_join (span_leaf SevenPrefixBounds.e00218 SevenCheckedRows.c00218) (span_leaf SevenPrefixBounds.e00219 SevenCheckedRows.c00219))) (span_join (span_join (span_leaf SevenPrefixBounds.e00220 SevenCheckedRows.c00220) (span_leaf SevenPrefixBounds.e00221 SevenCheckedRows.c00221)) (span_join (span_leaf SevenPrefixBounds.e00222 SevenCheckedRows.c00222) (span_leaf SevenPrefixBounds.e00223 SevenCheckedRows.c00223)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00224 SevenCheckedRows.c00224) (span_leaf SevenPrefixBounds.e00225 SevenCheckedRows.c00225)) (span_join (span_leaf SevenPrefixBounds.e00226 SevenCheckedRows.c00226) (span_leaf SevenPrefixBounds.e00227 SevenCheckedRows.c00227))) (span_join (span_join (span_leaf SevenPrefixBounds.e00228 SevenCheckedRows.c00228) (span_leaf SevenPrefixBounds.e00229 SevenCheckedRows.c00229)) (span_join (span_leaf SevenPrefixBounds.e00230 SevenCheckedRows.c00230) (span_leaf SevenPrefixBounds.e00231 SevenCheckedRows.c00231)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00232 SevenCheckedRows.c00232) (span_leaf SevenPrefixBounds.e00233 SevenCheckedRows.c00233)) (span_join (span_leaf SevenPrefixBounds.e00234 SevenCheckedRows.c00234) (span_leaf SevenPrefixBounds.e00235 SevenCheckedRows.c00235))) (span_join (span_join (span_leaf SevenPrefixBounds.e00236 SevenCheckedRows.c00236) (span_leaf SevenPrefixBounds.e00237 SevenCheckedRows.c00237)) (span_join (span_leaf SevenPrefixBounds.e00238 SevenCheckedRows.c00238) (span_leaf SevenPrefixBounds.e00239 SevenCheckedRows.c00239))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00240 SevenCheckedRows.c00240) (span_leaf SevenPrefixBounds.e00241 SevenCheckedRows.c00241)) (span_join (span_leaf SevenPrefixBounds.e00242 SevenCheckedRows.c00242) (span_leaf SevenPrefixBounds.e00243 SevenCheckedRows.c00243))) (span_join (span_join (span_leaf SevenPrefixBounds.e00244 SevenCheckedRows.c00244) (span_leaf SevenPrefixBounds.e00245 SevenCheckedRows.c00245)) (span_join (span_leaf SevenPrefixBounds.e00246 SevenCheckedRows.c00246) (span_leaf SevenPrefixBounds.e00247 SevenCheckedRows.c00247)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00248 SevenCheckedRows.c00248) (span_leaf SevenPrefixBounds.e00249 SevenCheckedRows.c00249)) (span_join (span_leaf SevenPrefixBounds.e00250 SevenCheckedRows.c00250) (span_leaf SevenPrefixBounds.e00251 SevenCheckedRows.c00251))) (span_join (span_join (span_leaf SevenPrefixBounds.e00252 SevenCheckedRows.c00252) (span_leaf SevenPrefixBounds.e00253 SevenCheckedRows.c00253)) (span_join (span_leaf SevenPrefixBounds.e00254 SevenCheckedRows.c00254) (span_leaf SevenPrefixBounds.e00255 SevenCheckedRows.c00255))))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00256 SevenCheckedRows.c00256) (span_leaf SevenPrefixBounds.e00257 SevenCheckedRows.c00257)) (span_join (span_leaf SevenPrefixBounds.e00258 SevenCheckedRows.c00258) (span_leaf SevenPrefixBounds.e00259 SevenCheckedRows.c00259))) (span_join (span_join (span_leaf SevenPrefixBounds.e00260 SevenCheckedRows.c00260) (span_leaf SevenPrefixBounds.e00261 SevenCheckedRows.c00261)) (span_join (span_leaf SevenPrefixBounds.e00262 SevenCheckedRows.c00262) (span_leaf SevenPrefixBounds.e00263 SevenCheckedRows.c00263)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00264 SevenCheckedRows.c00264) (span_leaf SevenPrefixBounds.e00265 SevenCheckedRows.c00265)) (span_join (span_leaf SevenPrefixBounds.e00266 SevenCheckedRows.c00266) (span_leaf SevenPrefixBounds.e00267 SevenCheckedRows.c00267))) (span_join (span_join (span_leaf SevenPrefixBounds.e00268 SevenCheckedRows.c00268) (span_leaf SevenPrefixBounds.e00269 SevenCheckedRows.c00269)) (span_join (span_leaf SevenPrefixBounds.e00270 SevenCheckedRows.c00270) (span_leaf SevenPrefixBounds.e00271 SevenCheckedRows.c00271))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00272 SevenCheckedRows.c00272) (span_leaf SevenPrefixBounds.e00273 SevenCheckedRows.c00273)) (span_join (span_leaf SevenPrefixBounds.e00274 SevenCheckedRows.c00274) (span_leaf SevenPrefixBounds.e00275 SevenCheckedRows.c00275))) (span_join (span_join (span_leaf SevenPrefixBounds.e00276 SevenCheckedRows.c00276) (span_leaf SevenPrefixBounds.e00277 SevenCheckedRows.c00277)) (span_join (span_leaf SevenPrefixBounds.e00278 SevenCheckedRows.c00278) (span_leaf SevenPrefixBounds.e00279 SevenCheckedRows.c00279)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00280 SevenCheckedRows.c00280) (span_leaf SevenPrefixBounds.e00281 SevenCheckedRows.c00281)) (span_join (span_leaf SevenPrefixBounds.e00282 SevenCheckedRows.c00282) (span_leaf SevenPrefixBounds.e00283 SevenCheckedRows.c00283))) (span_join (span_join (span_leaf SevenPrefixBounds.e00284 SevenCheckedRows.c00284) (span_leaf SevenPrefixBounds.e00285 SevenCheckedRows.c00285)) (span_join (span_leaf SevenPrefixBounds.e00286 SevenCheckedRows.c00286) (span_leaf SevenPrefixBounds.e00287 SevenCheckedRows.c00287)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00288 SevenCheckedRows.c00288) (span_leaf SevenPrefixBounds.e00289 SevenCheckedRows.c00289)) (span_join (span_leaf SevenPrefixBounds.e00290 SevenCheckedRows.c00290) (span_leaf SevenPrefixBounds.e00291 SevenCheckedRows.c00291))) (span_join (span_join (span_leaf SevenPrefixBounds.e00292 SevenCheckedRows.c00292) (span_leaf SevenPrefixBounds.e00293 SevenCheckedRows.c00293)) (span_join (span_leaf SevenPrefixBounds.e00294 SevenCheckedRows.c00294) (span_leaf SevenPrefixBounds.e00295 SevenCheckedRows.c00295)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00296 SevenCheckedRows.c00296) (span_leaf SevenPrefixBounds.e00297 SevenCheckedRows.c00297)) (span_join (span_leaf SevenPrefixBounds.e00298 SevenCheckedRows.c00298) (span_leaf SevenPrefixBounds.e00299 SevenCheckedRows.c00299))) (span_join (span_join (span_leaf SevenPrefixBounds.e00300 SevenCheckedRows.c00300) (span_leaf SevenPrefixBounds.e00301 SevenCheckedRows.c00301)) (span_join (span_leaf SevenPrefixBounds.e00302 SevenCheckedRows.c00302) (span_leaf SevenPrefixBounds.e00303 SevenCheckedRows.c00303))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00304 SevenCheckedRows.c00304) (span_leaf SevenPrefixBounds.e00305 SevenCheckedRows.c00305)) (span_join (span_leaf SevenPrefixBounds.e00306 SevenCheckedRows.c00306) (span_leaf SevenPrefixBounds.e00307 SevenCheckedRows.c00307))) (span_join (span_join (span_leaf SevenPrefixBounds.e00308 SevenCheckedRows.c00308) (span_leaf SevenPrefixBounds.e00309 SevenCheckedRows.c00309)) (span_join (span_leaf SevenPrefixBounds.e00310 SevenCheckedRows.c00310) (span_leaf SevenPrefixBounds.e00311 SevenCheckedRows.c00311)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00312 SevenCheckedRows.c00312) (span_leaf SevenPrefixBounds.e00313 SevenCheckedRows.c00313)) (span_join (span_leaf SevenPrefixBounds.e00314 SevenCheckedRows.c00314) (span_leaf SevenPrefixBounds.e00315 SevenCheckedRows.c00315))) (span_join (span_join (span_leaf SevenPrefixBounds.e00316 SevenCheckedRows.c00316) (span_leaf SevenPrefixBounds.e00317 SevenCheckedRows.c00317)) (span_join (span_leaf SevenPrefixBounds.e00318 SevenCheckedRows.c00318) (span_leaf SevenPrefixBounds.e00319 SevenCheckedRows.c00319))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00320 SevenCheckedRows.c00320) (span_leaf SevenPrefixBounds.e00321 SevenCheckedRows.c00321)) (span_join (span_leaf SevenPrefixBounds.e00322 SevenCheckedRows.c00322) (span_leaf SevenPrefixBounds.e00323 SevenCheckedRows.c00323))) (span_join (span_join (span_leaf SevenPrefixBounds.e00324 SevenCheckedRows.c00324) (span_leaf SevenPrefixBounds.e00325 SevenCheckedRows.c00325)) (span_join (span_leaf SevenPrefixBounds.e00326 SevenCheckedRows.c00326) (span_leaf SevenPrefixBounds.e00327 SevenCheckedRows.c00327)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00328 SevenCheckedRows.c00328) (span_leaf SevenPrefixBounds.e00329 SevenCheckedRows.c00329)) (span_join (span_leaf SevenPrefixBounds.e00330 SevenCheckedRows.c00330) (span_leaf SevenPrefixBounds.e00331 SevenCheckedRows.c00331))) (span_join (span_join (span_leaf SevenPrefixBounds.e00332 SevenCheckedRows.c00332) (span_leaf SevenPrefixBounds.e00333 SevenCheckedRows.c00333)) (span_join (span_leaf SevenPrefixBounds.e00334 SevenCheckedRows.c00334) (span_leaf SevenPrefixBounds.e00335 SevenCheckedRows.c00335))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00336 SevenCheckedRows.c00336) (span_leaf SevenPrefixBounds.e00337 SevenCheckedRows.c00337)) (span_join (span_leaf SevenPrefixBounds.e00338 SevenCheckedRows.c00338) (span_leaf SevenPrefixBounds.e00339 SevenCheckedRows.c00339))) (span_join (span_join (span_leaf SevenPrefixBounds.e00340 SevenCheckedRows.c00340) (span_leaf SevenPrefixBounds.e00341 SevenCheckedRows.c00341)) (span_join (span_leaf SevenPrefixBounds.e00342 SevenCheckedRows.c00342) (span_leaf SevenPrefixBounds.e00343 SevenCheckedRows.c00343)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00344 SevenCheckedRows.c00344) (span_leaf SevenPrefixBounds.e00345 SevenCheckedRows.c00345)) (span_join (span_leaf SevenPrefixBounds.e00346 SevenCheckedRows.c00346) (span_leaf SevenPrefixBounds.e00347 SevenCheckedRows.c00347))) (span_join (span_join (span_leaf SevenPrefixBounds.e00348 SevenCheckedRows.c00348) (span_leaf SevenPrefixBounds.e00349 SevenCheckedRows.c00349)) (span_join (span_leaf SevenPrefixBounds.e00350 SevenCheckedRows.c00350) (span_leaf SevenPrefixBounds.e00351 SevenCheckedRows.c00351)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00352 SevenCheckedRows.c00352) (span_leaf SevenPrefixBounds.e00353 SevenCheckedRows.c00353)) (span_join (span_leaf SevenPrefixBounds.e00354 SevenCheckedRows.c00354) (span_leaf SevenPrefixBounds.e00355 SevenCheckedRows.c00355))) (span_join (span_join (span_leaf SevenPrefixBounds.e00356 SevenCheckedRows.c00356) (span_leaf SevenPrefixBounds.e00357 SevenCheckedRows.c00357)) (span_join (span_leaf SevenPrefixBounds.e00358 SevenCheckedRows.c00358) (span_leaf SevenPrefixBounds.e00359 SevenCheckedRows.c00359)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00360 SevenCheckedRows.c00360) (span_leaf SevenPrefixBounds.e00361 SevenCheckedRows.c00361)) (span_join (span_leaf SevenPrefixBounds.e00362 SevenCheckedRows.c00362) (span_leaf SevenPrefixBounds.e00363 SevenCheckedRows.c00363))) (span_join (span_join (span_leaf SevenPrefixBounds.e00364 SevenCheckedRows.c00364) (span_leaf SevenPrefixBounds.e00365 SevenCheckedRows.c00365)) (span_join (span_leaf SevenPrefixBounds.e00366 SevenCheckedRows.c00366) (span_leaf SevenPrefixBounds.e00367 SevenCheckedRows.c00367))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00368 SevenCheckedRows.c00368) (span_leaf SevenPrefixBounds.e00369 SevenCheckedRows.c00369)) (span_join (span_leaf SevenPrefixBounds.e00370 SevenCheckedRows.c00370) (span_leaf SevenPrefixBounds.e00371 SevenCheckedRows.c00371))) (span_join (span_join (span_leaf SevenPrefixBounds.e00372 SevenCheckedRows.c00372) (span_leaf SevenPrefixBounds.e00373 SevenCheckedRows.c00373)) (span_join (span_leaf SevenPrefixBounds.e00374 SevenCheckedRows.c00374) (span_leaf SevenPrefixBounds.e00375 SevenCheckedRows.c00375)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00376 SevenCheckedRows.c00376) (span_leaf SevenPrefixBounds.e00377 SevenCheckedRows.c00377)) (span_join (span_leaf SevenPrefixBounds.e00378 SevenCheckedRows.c00378) (span_leaf SevenPrefixBounds.e00379 SevenCheckedRows.c00379))) (span_join (span_join (span_leaf SevenPrefixBounds.e00380 SevenCheckedRows.c00380) (span_leaf SevenPrefixBounds.e00381 SevenCheckedRows.c00381)) (span_join (span_leaf SevenPrefixBounds.e00382 SevenCheckedRows.c00382) (span_leaf SevenPrefixBounds.e00383 SevenCheckedRows.c00383)))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00384 SevenCheckedRows.c00384) (span_leaf SevenPrefixBounds.e00385 SevenCheckedRows.c00385)) (span_join (span_leaf SevenPrefixBounds.e00386 SevenCheckedRows.c00386) (span_leaf SevenPrefixBounds.e00387 SevenCheckedRows.c00387))) (span_join (span_join (span_leaf SevenPrefixBounds.e00388 SevenCheckedRows.c00388) (span_leaf SevenPrefixBounds.e00389 SevenCheckedRows.c00389)) (span_join (span_leaf SevenPrefixBounds.e00390 SevenCheckedRows.c00390) (span_leaf SevenPrefixBounds.e00391 SevenCheckedRows.c00391)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00392 SevenCheckedRows.c00392) (span_leaf SevenPrefixBounds.e00393 SevenCheckedRows.c00393)) (span_join (span_leaf SevenPrefixBounds.e00394 SevenCheckedRows.c00394) (span_leaf SevenPrefixBounds.e00395 SevenCheckedRows.c00395))) (span_join (span_join (span_leaf SevenPrefixBounds.e00396 SevenCheckedRows.c00396) (span_leaf SevenPrefixBounds.e00397 SevenCheckedRows.c00397)) (span_join (span_leaf SevenPrefixBounds.e00398 SevenCheckedRows.c00398) (span_leaf SevenPrefixBounds.e00399 SevenCheckedRows.c00399))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00400 SevenCheckedRows.c00400) (span_leaf SevenPrefixBounds.e00401 SevenCheckedRows.c00401)) (span_join (span_leaf SevenPrefixBounds.e00402 SevenCheckedRows.c00402) (span_leaf SevenPrefixBounds.e00403 SevenCheckedRows.c00403))) (span_join (span_join (span_leaf SevenPrefixBounds.e00404 SevenCheckedRows.c00404) (span_leaf SevenPrefixBounds.e00405 SevenCheckedRows.c00405)) (span_join (span_leaf SevenPrefixBounds.e00406 SevenCheckedRows.c00406) (span_leaf SevenPrefixBounds.e00407 SevenCheckedRows.c00407)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00408 SevenCheckedRows.c00408) (span_leaf SevenPrefixBounds.e00409 SevenCheckedRows.c00409)) (span_join (span_leaf SevenPrefixBounds.e00410 SevenCheckedRows.c00410) (span_leaf SevenPrefixBounds.e00411 SevenCheckedRows.c00411))) (span_join (span_join (span_leaf SevenPrefixBounds.e00412 SevenCheckedRows.c00412) (span_leaf SevenPrefixBounds.e00413 SevenCheckedRows.c00413)) (span_join (span_leaf SevenPrefixBounds.e00414 SevenCheckedRows.c00414) (span_leaf SevenPrefixBounds.e00415 SevenCheckedRows.c00415)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00416 SevenCheckedRows.c00416) (span_leaf SevenPrefixBounds.e00417 SevenCheckedRows.c00417)) (span_join (span_leaf SevenPrefixBounds.e00418 SevenCheckedRows.c00418) (span_leaf SevenPrefixBounds.e00419 SevenCheckedRows.c00419))) (span_join (span_join (span_leaf SevenPrefixBounds.e00420 SevenCheckedRows.c00420) (span_leaf SevenPrefixBounds.e00421 SevenCheckedRows.c00421)) (span_join (span_leaf SevenPrefixBounds.e00422 SevenCheckedRows.c00422) (span_leaf SevenPrefixBounds.e00423 SevenCheckedRows.c00423)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00424 SevenCheckedRows.c00424) (span_leaf SevenPrefixBounds.e00425 SevenCheckedRows.c00425)) (span_join (span_leaf SevenPrefixBounds.e00426 SevenCheckedRows.c00426) (span_leaf SevenPrefixBounds.e00427 SevenCheckedRows.c00427))) (span_join (span_join (span_leaf SevenPrefixBounds.e00428 SevenCheckedRows.c00428) (span_leaf SevenPrefixBounds.e00429 SevenCheckedRows.c00429)) (span_join (span_leaf SevenPrefixBounds.e00430 SevenCheckedRows.c00430) (span_leaf SevenPrefixBounds.e00431 SevenCheckedRows.c00431))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00432 SevenCheckedRows.c00432) (span_leaf SevenPrefixBounds.e00433 SevenCheckedRows.c00433)) (span_join (span_leaf SevenPrefixBounds.e00434 SevenCheckedRows.c00434) (span_leaf SevenPrefixBounds.e00435 SevenCheckedRows.c00435))) (span_join (span_join (span_leaf SevenPrefixBounds.e00436 SevenCheckedRows.c00436) (span_leaf SevenPrefixBounds.e00437 SevenCheckedRows.c00437)) (span_join (span_leaf SevenPrefixBounds.e00438 SevenCheckedRows.c00438) (span_leaf SevenPrefixBounds.e00439 SevenCheckedRows.c00439)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00440 SevenCheckedRows.c00440) (span_leaf SevenPrefixBounds.e00441 SevenCheckedRows.c00441)) (span_join (span_leaf SevenPrefixBounds.e00442 SevenCheckedRows.c00442) (span_leaf SevenPrefixBounds.e00443 SevenCheckedRows.c00443))) (span_join (span_join (span_leaf SevenPrefixBounds.e00444 SevenCheckedRows.c00444) (span_leaf SevenPrefixBounds.e00445 SevenCheckedRows.c00445)) (span_join (span_leaf SevenPrefixBounds.e00446 SevenCheckedRows.c00446) (span_leaf SevenPrefixBounds.e00447 SevenCheckedRows.c00447))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00448 SevenCheckedRows.c00448) (span_leaf SevenPrefixBounds.e00449 SevenCheckedRows.c00449)) (span_join (span_leaf SevenPrefixBounds.e00450 SevenCheckedRows.c00450) (span_leaf SevenPrefixBounds.e00451 SevenCheckedRows.c00451))) (span_join (span_join (span_leaf SevenPrefixBounds.e00452 SevenCheckedRows.c00452) (span_leaf SevenPrefixBounds.e00453 SevenCheckedRows.c00453)) (span_join (span_leaf SevenPrefixBounds.e00454 SevenCheckedRows.c00454) (span_leaf SevenPrefixBounds.e00455 SevenCheckedRows.c00455)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00456 SevenCheckedRows.c00456) (span_leaf SevenPrefixBounds.e00457 SevenCheckedRows.c00457)) (span_join (span_leaf SevenPrefixBounds.e00458 SevenCheckedRows.c00458) (span_leaf SevenPrefixBounds.e00459 SevenCheckedRows.c00459))) (span_join (span_join (span_leaf SevenPrefixBounds.e00460 SevenCheckedRows.c00460) (span_leaf SevenPrefixBounds.e00461 SevenCheckedRows.c00461)) (span_join (span_leaf SevenPrefixBounds.e00462 SevenCheckedRows.c00462) (span_leaf SevenPrefixBounds.e00463 SevenCheckedRows.c00463))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00464 SevenCheckedRows.c00464) (span_leaf SevenPrefixBounds.e00465 SevenCheckedRows.c00465)) (span_join (span_leaf SevenPrefixBounds.e00466 SevenCheckedRows.c00466) (span_leaf SevenPrefixBounds.e00467 SevenCheckedRows.c00467))) (span_join (span_join (span_leaf SevenPrefixBounds.e00468 SevenCheckedRows.c00468) (span_leaf SevenPrefixBounds.e00469 SevenCheckedRows.c00469)) (span_join (span_leaf SevenPrefixBounds.e00470 SevenCheckedRows.c00470) (span_leaf SevenPrefixBounds.e00471 SevenCheckedRows.c00471)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00472 SevenCheckedRows.c00472) (span_leaf SevenPrefixBounds.e00473 SevenCheckedRows.c00473)) (span_join (span_leaf SevenPrefixBounds.e00474 SevenCheckedRows.c00474) (span_leaf SevenPrefixBounds.e00475 SevenCheckedRows.c00475))) (span_join (span_join (span_leaf SevenPrefixBounds.e00476 SevenCheckedRows.c00476) (span_leaf SevenPrefixBounds.e00477 SevenCheckedRows.c00477)) (span_join (span_leaf SevenPrefixBounds.e00478 SevenCheckedRows.c00478) (span_leaf SevenPrefixBounds.e00479 SevenCheckedRows.c00479)))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00480 SevenCheckedRows.c00480) (span_leaf SevenPrefixBounds.e00481 SevenCheckedRows.c00481)) (span_join (span_leaf SevenPrefixBounds.e00482 SevenCheckedRows.c00482) (span_leaf SevenPrefixBounds.e00483 SevenCheckedRows.c00483))) (span_join (span_join (span_leaf SevenPrefixBounds.e00484 SevenCheckedRows.c00484) (span_leaf SevenPrefixBounds.e00485 SevenCheckedRows.c00485)) (span_join (span_leaf SevenPrefixBounds.e00486 SevenCheckedRows.c00486) (span_leaf SevenPrefixBounds.e00487 SevenCheckedRows.c00487)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00488 SevenCheckedRows.c00488) (span_leaf SevenPrefixBounds.e00489 SevenCheckedRows.c00489)) (span_join (span_leaf SevenPrefixBounds.e00490 SevenCheckedRows.c00490) (span_leaf SevenPrefixBounds.e00491 SevenCheckedRows.c00491))) (span_join (span_join (span_leaf SevenPrefixBounds.e00492 SevenCheckedRows.c00492) (span_leaf SevenPrefixBounds.e00493 SevenCheckedRows.c00493)) (span_join (span_leaf SevenPrefixBounds.e00494 SevenCheckedRows.c00494) (span_leaf SevenPrefixBounds.e00495 SevenCheckedRows.c00495))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00496 SevenCheckedRows.c00496) (span_leaf SevenPrefixBounds.e00497 SevenCheckedRows.c00497)) (span_join (span_leaf SevenPrefixBounds.e00498 SevenCheckedRows.c00498) (span_leaf SevenPrefixBounds.e00499 SevenCheckedRows.c00499))) (span_join (span_join (span_leaf SevenPrefixBounds.e00500 SevenCheckedRows.c00500) (span_leaf SevenPrefixBounds.e00501 SevenCheckedRows.c00501)) (span_join (span_leaf SevenPrefixBounds.e00502 SevenCheckedRows.c00502) (span_leaf SevenPrefixBounds.e00503 SevenCheckedRows.c00503)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00504 SevenCheckedRows.c00504) (span_leaf SevenPrefixBounds.e00505 SevenCheckedRows.c00505)) (span_join (span_leaf SevenPrefixBounds.e00506 SevenCheckedRows.c00506) (span_leaf SevenPrefixBounds.e00507 SevenCheckedRows.c00507))) (span_join (span_join (span_leaf SevenPrefixBounds.e00508 SevenCheckedRows.c00508) (span_leaf SevenPrefixBounds.e00509 SevenCheckedRows.c00509)) (span_join (span_leaf SevenPrefixBounds.e00510 SevenCheckedRows.c00510) (span_leaf SevenPrefixBounds.e00511 SevenCheckedRows.c00511))))))))))⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00512 : slice 5 17 263 9582 9838 = SevenPrefixNumbers.s00512 := by decide +kernel
theorem e00513 : slice 5 17 263 9838 10094 = SevenPrefixNumbers.s00513 := by decide +kernel
theorem e00514 : slice 5 17 263 10094 10350 = SevenPrefixNumbers.s00514 := by decide +kernel
theorem e00515 : slice 5 17 263 10350 10606 = SevenPrefixNumbers.s00515 := by decide +kernel
theorem e00516 : slice 5 17 263 10606 10862 = SevenPrefixNumbers.s00516 := by decide +kernel
theorem e00517 : slice 5 17 263 10862 11118 = SevenPrefixNumbers.s00517 := by decide +kernel
theorem e00518 : slice 5 17 263 11118 11374 = SevenPrefixNumbers.s00518 := by decide +kernel
theorem e00519 : slice 5 17 263 11374 11630 = SevenPrefixNumbers.s00519 := by decide +kernel
theorem e00520 : slice 5 17 263 11630 11886 = SevenPrefixNumbers.s00520 := by decide +kernel
theorem e00521 : slice 5 17 263 11886 12142 = SevenPrefixNumbers.s00521 := by decide +kernel
theorem e00522 : slice 5 17 263 12142 12398 = SevenPrefixNumbers.s00522 := by decide +kernel
theorem e00523 : slice 5 17 263 12398 12654 = SevenPrefixNumbers.s00523 := by decide +kernel
theorem e00524 : slice 5 17 263 12654 12910 = SevenPrefixNumbers.s00524 := by decide +kernel
theorem e00525 : slice 5 17 263 12910 13166 = SevenPrefixNumbers.s00525 := by decide +kernel
theorem e00526 : slice 5 17 263 13166 13422 = SevenPrefixNumbers.s00526 := by decide +kernel
theorem e00527 : slice 5 17 263 13422 13678 = SevenPrefixNumbers.s00527 := by decide +kernel
theorem e00528 : slice 5 17 263 13678 13934 = SevenPrefixNumbers.s00528 := by decide +kernel
theorem e00529 : slice 5 17 263 13934 14190 = SevenPrefixNumbers.s00529 := by decide +kernel
theorem e00530 : slice 5 17 263 14190 14446 = SevenPrefixNumbers.s00530 := by decide +kernel
theorem e00531 : slice 5 17 263 14446 14702 = SevenPrefixNumbers.s00531 := by decide +kernel
theorem e00532 : slice 5 17 263 14702 14958 = SevenPrefixNumbers.s00532 := by decide +kernel
theorem e00533 : slice 5 17 263 14958 15214 = SevenPrefixNumbers.s00533 := by decide +kernel
theorem e00534 : slice 5 17 263 15214 15470 = SevenPrefixNumbers.s00534 := by decide +kernel
theorem e00535 : slice 5 17 263 15470 15726 = SevenPrefixNumbers.s00535 := by decide +kernel
theorem e00536 : slice 5 17 263 15726 15982 = SevenPrefixNumbers.s00536 := by decide +kernel
theorem e00537 : slice 5 17 263 15982 16238 = SevenPrefixNumbers.s00537 := by decide +kernel
theorem e00538 : slice 5 17 263 16238 16494 = SevenPrefixNumbers.s00538 := by decide +kernel
theorem e00539 : slice 5 17 263 16494 16750 = SevenPrefixNumbers.s00539 := by decide +kernel
theorem e00540 : slice 5 17 263 16750 17006 = SevenPrefixNumbers.s00540 := by decide +kernel
theorem e00541 : slice 5 17 263 17006 17262 = SevenPrefixNumbers.s00541 := by decide +kernel
theorem e00542 : slice 5 17 263 17262 17518 = SevenPrefixNumbers.s00542 := by decide +kernel
theorem e00543 : slice 5 17 263 17518 17774 = SevenPrefixNumbers.s00543 := by decide +kernel
theorem e00544 : slice 5 17 263 17774 18030 = SevenPrefixNumbers.s00544 := by decide +kernel
theorem e00545 : slice 5 17 263 18030 18286 = SevenPrefixNumbers.s00545 := by decide +kernel
theorem e00546 : slice 5 17 263 18286 18542 = SevenPrefixNumbers.s00546 := by decide +kernel
theorem e00547 : slice 5 17 263 18542 18798 = SevenPrefixNumbers.s00547 := by decide +kernel
theorem e00548 : slice 5 17 263 18798 19054 = SevenPrefixNumbers.s00548 := by decide +kernel
theorem e00549 : slice 5 17 263 19054 19310 = SevenPrefixNumbers.s00549 := by decide +kernel
theorem e00550 : slice 5 17 263 19310 19566 = SevenPrefixNumbers.s00550 := by decide +kernel
theorem e00551 : slice 5 17 263 19566 19822 = SevenPrefixNumbers.s00551 := by decide +kernel
theorem e00552 : slice 5 17 263 19822 20078 = SevenPrefixNumbers.s00552 := by decide +kernel
theorem e00553 : slice 5 17 263 20078 20334 = SevenPrefixNumbers.s00553 := by decide +kernel
theorem e00554 : slice 5 17 263 20334 20590 = SevenPrefixNumbers.s00554 := by decide +kernel
theorem e00555 : slice 5 17 263 20590 20846 = SevenPrefixNumbers.s00555 := by decide +kernel
theorem e00556 : slice 5 17 263 20846 21102 = SevenPrefixNumbers.s00556 := by decide +kernel
theorem e00557 : slice 5 17 263 21102 21358 = SevenPrefixNumbers.s00557 := by decide +kernel
theorem e00558 : slice 5 17 263 21358 21614 = SevenPrefixNumbers.s00558 := by decide +kernel
theorem e00559 : slice 5 17 263 21614 21870 = SevenPrefixNumbers.s00559 := by decide +kernel
theorem e00560 : slice 5 17 263 21870 22126 = SevenPrefixNumbers.s00560 := by decide +kernel
theorem e00561 : slice 5 17 263 22126 22382 = SevenPrefixNumbers.s00561 := by decide +kernel
theorem e00562 : slice 5 17 263 22382 22638 = SevenPrefixNumbers.s00562 := by decide +kernel
theorem e00563 : slice 5 17 263 22638 22894 = SevenPrefixNumbers.s00563 := by decide +kernel
theorem e00564 : slice 5 17 263 22894 23150 = SevenPrefixNumbers.s00564 := by decide +kernel
theorem e00565 : slice 5 17 263 23150 23406 = SevenPrefixNumbers.s00565 := by decide +kernel
theorem e00566 : slice 5 17 263 23406 23662 = SevenPrefixNumbers.s00566 := by decide +kernel
theorem e00567 : slice 5 17 263 23662 23918 = SevenPrefixNumbers.s00567 := by decide +kernel
theorem e00568 : slice 5 17 263 23918 24174 = SevenPrefixNumbers.s00568 := by decide +kernel
theorem e00569 : slice 5 17 263 24174 24430 = SevenPrefixNumbers.s00569 := by decide +kernel
theorem e00570 : slice 5 17 263 24430 24686 = SevenPrefixNumbers.s00570 := by decide +kernel
theorem e00571 : slice 5 17 263 24686 24942 = SevenPrefixNumbers.s00571 := by decide +kernel
theorem e00572 : slice 5 17 263 24942 25198 = SevenPrefixNumbers.s00572 := by decide +kernel
theorem e00573 : slice 5 17 263 25198 25454 = SevenPrefixNumbers.s00573 := by decide +kernel
theorem e00574 : slice 5 17 263 25454 25710 = SevenPrefixNumbers.s00574 := by decide +kernel
theorem e00575 : slice 5 17 263 25710 25966 = SevenPrefixNumbers.s00575 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00576 : slice 5 17 263 25966 26222 = SevenPrefixNumbers.s00576 := by decide +kernel
theorem e00577 : slice 5 17 263 26222 26478 = SevenPrefixNumbers.s00577 := by decide +kernel
theorem e00578 : slice 5 17 263 26478 26734 = SevenPrefixNumbers.s00578 := by decide +kernel
theorem e00579 : slice 5 17 263 26734 26990 = SevenPrefixNumbers.s00579 := by decide +kernel
theorem e00580 : slice 5 17 263 26990 27246 = SevenPrefixNumbers.s00580 := by decide +kernel
theorem e00581 : slice 5 17 263 27246 27502 = SevenPrefixNumbers.s00581 := by decide +kernel
theorem e00582 : slice 5 17 263 27502 27758 = SevenPrefixNumbers.s00582 := by decide +kernel
theorem e00583 : slice 5 17 263 27758 28014 = SevenPrefixNumbers.s00583 := by decide +kernel
theorem e00584 : slice 5 17 263 28014 28270 = SevenPrefixNumbers.s00584 := by decide +kernel
theorem e00585 : slice 5 17 263 28270 28526 = SevenPrefixNumbers.s00585 := by decide +kernel
theorem e00586 : slice 5 17 263 28526 28746 = SevenPrefixNumbers.s00586 := by decide +kernel
theorem e00587 : slice 5 17 269 5278 5534 = SevenPrefixNumbers.s00587 := by decide +kernel
theorem e00588 : slice 5 17 269 5534 5790 = SevenPrefixNumbers.s00588 := by decide +kernel
theorem e00589 : slice 5 17 269 5790 6046 = SevenPrefixNumbers.s00589 := by decide +kernel
theorem e00590 : slice 5 17 269 6046 6302 = SevenPrefixNumbers.s00590 := by decide +kernel
theorem e00591 : slice 5 17 269 6302 6558 = SevenPrefixNumbers.s00591 := by decide +kernel
theorem e00592 : slice 5 17 269 6558 6814 = SevenPrefixNumbers.s00592 := by decide +kernel
theorem e00593 : slice 5 17 269 6814 7070 = SevenPrefixNumbers.s00593 := by decide +kernel
theorem e00594 : slice 5 17 269 7070 7326 = SevenPrefixNumbers.s00594 := by decide +kernel
theorem e00595 : slice 5 17 269 7326 7582 = SevenPrefixNumbers.s00595 := by decide +kernel
theorem e00596 : slice 5 17 269 7582 7838 = SevenPrefixNumbers.s00596 := by decide +kernel
theorem e00597 : slice 5 17 269 7838 8094 = SevenPrefixNumbers.s00597 := by decide +kernel
theorem e00598 : slice 5 17 269 8094 8350 = SevenPrefixNumbers.s00598 := by decide +kernel
theorem e00599 : slice 5 17 269 8350 8606 = SevenPrefixNumbers.s00599 := by decide +kernel
theorem e00600 : slice 5 17 269 8606 8862 = SevenPrefixNumbers.s00600 := by decide +kernel
theorem e00601 : slice 5 17 269 8862 9118 = SevenPrefixNumbers.s00601 := by decide +kernel
theorem e00602 : slice 5 17 269 9118 9374 = SevenPrefixNumbers.s00602 := by decide +kernel
theorem e00603 : slice 5 17 269 9374 9630 = SevenPrefixNumbers.s00603 := by decide +kernel
theorem e00604 : slice 5 17 269 9630 9886 = SevenPrefixNumbers.s00604 := by decide +kernel
theorem e00605 : slice 5 17 269 9886 10142 = SevenPrefixNumbers.s00605 := by decide +kernel
theorem e00606 : slice 5 17 269 10142 10398 = SevenPrefixNumbers.s00606 := by decide +kernel
theorem e00607 : slice 5 17 269 10398 10654 = SevenPrefixNumbers.s00607 := by decide +kernel
theorem e00608 : slice 5 17 269 10654 10910 = SevenPrefixNumbers.s00608 := by decide +kernel
theorem e00609 : slice 5 17 269 10910 11166 = SevenPrefixNumbers.s00609 := by decide +kernel
theorem e00610 : slice 5 17 269 11166 11422 = SevenPrefixNumbers.s00610 := by decide +kernel
theorem e00611 : slice 5 17 269 11422 11678 = SevenPrefixNumbers.s00611 := by decide +kernel
theorem e00612 : slice 5 17 269 11678 11934 = SevenPrefixNumbers.s00612 := by decide +kernel
theorem e00613 : slice 5 17 269 11934 12190 = SevenPrefixNumbers.s00613 := by decide +kernel
theorem e00614 : slice 5 17 269 12190 12446 = SevenPrefixNumbers.s00614 := by decide +kernel
theorem e00615 : slice 5 17 269 12446 12702 = SevenPrefixNumbers.s00615 := by decide +kernel
theorem e00616 : slice 5 17 269 12702 12958 = SevenPrefixNumbers.s00616 := by decide +kernel
theorem e00617 : slice 5 17 269 12958 13214 = SevenPrefixNumbers.s00617 := by decide +kernel
theorem e00618 : slice 5 17 269 13214 13470 = SevenPrefixNumbers.s00618 := by decide +kernel
theorem e00619 : slice 5 17 269 13470 13726 = SevenPrefixNumbers.s00619 := by decide +kernel
theorem e00620 : slice 5 17 269 13726 13982 = SevenPrefixNumbers.s00620 := by decide +kernel
theorem e00621 : slice 5 17 269 13982 14238 = SevenPrefixNumbers.s00621 := by decide +kernel
theorem e00622 : slice 5 17 269 14238 14494 = SevenPrefixNumbers.s00622 := by decide +kernel
theorem e00623 : slice 5 17 269 14494 14750 = SevenPrefixNumbers.s00623 := by decide +kernel
theorem e00624 : slice 5 17 269 14750 15006 = SevenPrefixNumbers.s00624 := by decide +kernel
theorem e00625 : slice 5 17 269 15006 15262 = SevenPrefixNumbers.s00625 := by decide +kernel
theorem e00626 : slice 5 17 269 15262 15518 = SevenPrefixNumbers.s00626 := by decide +kernel
theorem e00627 : slice 5 17 269 15518 15774 = SevenPrefixNumbers.s00627 := by decide +kernel
theorem e00628 : slice 5 17 269 15774 15833 = SevenPrefixNumbers.s00628 := by decide +kernel
theorem e00629 : slice 5 17 277 3365 3621 = SevenPrefixNumbers.s00629 := by decide +kernel
theorem e00630 : slice 5 17 277 3621 3877 = SevenPrefixNumbers.s00630 := by decide +kernel
theorem e00631 : slice 5 17 277 3877 4133 = SevenPrefixNumbers.s00631 := by decide +kernel
theorem e00632 : slice 5 17 277 4133 4389 = SevenPrefixNumbers.s00632 := by decide +kernel
theorem e00633 : slice 5 17 277 4389 4645 = SevenPrefixNumbers.s00633 := by decide +kernel
theorem e00634 : slice 5 17 277 4645 4901 = SevenPrefixNumbers.s00634 := by decide +kernel
theorem e00635 : slice 5 17 277 4901 5157 = SevenPrefixNumbers.s00635 := by decide +kernel
theorem e00636 : slice 5 17 277 5157 5413 = SevenPrefixNumbers.s00636 := by decide +kernel
theorem e00637 : slice 5 17 277 5413 5669 = SevenPrefixNumbers.s00637 := by decide +kernel
theorem e00638 : slice 5 17 277 5669 5925 = SevenPrefixNumbers.s00638 := by decide +kernel
theorem e00639 : slice 5 17 277 5925 6181 = SevenPrefixNumbers.s00639 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00512 : s00512.all (checked 5 17 263) = true := by decide +kernel
theorem c00513 : s00513.all (checked 5 17 263) = true := by decide +kernel
theorem c00514 : s00514.all (checked 5 17 263) = true := by decide +kernel
theorem c00515 : s00515.all (checked 5 17 263) = true := by decide +kernel
theorem c00516 : s00516.all (checked 5 17 263) = true := by decide +kernel
theorem c00517 : s00517.all (checked 5 17 263) = true := by decide +kernel
theorem c00518 : s00518.all (checked 5 17 263) = true := by decide +kernel
theorem c00519 : s00519.all (checked 5 17 263) = true := by decide +kernel
theorem c00520 : s00520.all (checked 5 17 263) = true := by decide +kernel
theorem c00521 : s00521.all (checked 5 17 263) = true := by decide +kernel
theorem c00522 : s00522.all (checked 5 17 263) = true := by decide +kernel
theorem c00523 : s00523.all (checked 5 17 263) = true := by decide +kernel
theorem c00524 : s00524.all (checked 5 17 263) = true := by decide +kernel
theorem c00525 : s00525.all (checked 5 17 263) = true := by decide +kernel
theorem c00526 : s00526.all (checked 5 17 263) = true := by decide +kernel
theorem c00527 : s00527.all (checked 5 17 263) = true := by decide +kernel
theorem c00528 : s00528.all (checked 5 17 263) = true := by decide +kernel
theorem c00529 : s00529.all (checked 5 17 263) = true := by decide +kernel
theorem c00530 : s00530.all (checked 5 17 263) = true := by decide +kernel
theorem c00531 : s00531.all (checked 5 17 263) = true := by decide +kernel
theorem c00532 : s00532.all (checked 5 17 263) = true := by decide +kernel
theorem c00533 : s00533.all (checked 5 17 263) = true := by decide +kernel
theorem c00534 : s00534.all (checked 5 17 263) = true := by decide +kernel
theorem c00535 : s00535.all (checked 5 17 263) = true := by decide +kernel
theorem c00536 : s00536.all (checked 5 17 263) = true := by decide +kernel
theorem c00537 : s00537.all (checked 5 17 263) = true := by decide +kernel
theorem c00538 : s00538.all (checked 5 17 263) = true := by decide +kernel
theorem c00539 : s00539.all (checked 5 17 263) = true := by decide +kernel
theorem c00540 : s00540.all (checked 5 17 263) = true := by decide +kernel
theorem c00541 : s00541.all (checked 5 17 263) = true := by decide +kernel
theorem c00542 : s00542.all (checked 5 17 263) = true := by decide +kernel
theorem c00543 : s00543.all (checked 5 17 263) = true := by decide +kernel
theorem c00544 : s00544.all (checked 5 17 263) = true := by decide +kernel
theorem c00545 : s00545.all (checked 5 17 263) = true := by decide +kernel
theorem c00546 : s00546.all (checked 5 17 263) = true := by decide +kernel
theorem c00547 : s00547.all (checked 5 17 263) = true := by decide +kernel
theorem c00548 : s00548.all (checked 5 17 263) = true := by decide +kernel
theorem c00549 : s00549.all (checked 5 17 263) = true := by decide +kernel
theorem c00550 : s00550.all (checked 5 17 263) = true := by decide +kernel
theorem c00551 : s00551.all (checked 5 17 263) = true := by decide +kernel
theorem c00552 : s00552.all (checked 5 17 263) = true := by decide +kernel
theorem c00553 : s00553.all (checked 5 17 263) = true := by decide +kernel
theorem c00554 : s00554.all (checked 5 17 263) = true := by decide +kernel
theorem c00555 : s00555.all (checked 5 17 263) = true := by decide +kernel
theorem c00556 : s00556.all (checked 5 17 263) = true := by decide +kernel
theorem c00557 : s00557.all (checked 5 17 263) = true := by decide +kernel
theorem c00558 : s00558.all (checked 5 17 263) = true := by decide +kernel
theorem c00559 : s00559.all (checked 5 17 263) = true := by decide +kernel
theorem c00560 : s00560.all (checked 5 17 263) = true := by decide +kernel
theorem c00561 : s00561.all (checked 5 17 263) = true := by decide +kernel
theorem c00562 : s00562.all (checked 5 17 263) = true := by decide +kernel
theorem c00563 : s00563.all (checked 5 17 263) = true := by decide +kernel
theorem c00564 : s00564.all (checked 5 17 263) = true := by decide +kernel
theorem c00565 : s00565.all (checked 5 17 263) = true := by decide +kernel
theorem c00566 : s00566.all (checked 5 17 263) = true := by decide +kernel
theorem c00567 : s00567.all (checked 5 17 263) = true := by decide +kernel
theorem c00568 : s00568.all (checked 5 17 263) = true := by decide +kernel
theorem c00569 : s00569.all (checked 5 17 263) = true := by decide +kernel
theorem c00570 : s00570.all (checked 5 17 263) = true := by decide +kernel
theorem c00571 : s00571.all (checked 5 17 263) = true := by decide +kernel
theorem c00572 : s00572.all (checked 5 17 263) = true := by decide +kernel
theorem c00573 : s00573.all (checked 5 17 263) = true := by decide +kernel
theorem c00574 : s00574.all (checked 5 17 263) = true := by decide +kernel
theorem c00575 : s00575.all (checked 5 17 263) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00576 : s00576.all (checked 5 17 263) = true := by decide +kernel
theorem c00577 : s00577.all (checked 5 17 263) = true := by decide +kernel
theorem c00578 : s00578.all (checked 5 17 263) = true := by decide +kernel
theorem c00579 : s00579.all (checked 5 17 263) = true := by decide +kernel
theorem c00580 : s00580.all (checked 5 17 263) = true := by decide +kernel
theorem c00581 : s00581.all (checked 5 17 263) = true := by decide +kernel
theorem c00582 : s00582.all (checked 5 17 263) = true := by decide +kernel
theorem c00583 : s00583.all (checked 5 17 263) = true := by decide +kernel
theorem c00584 : s00584.all (checked 5 17 263) = true := by decide +kernel
theorem c00585 : s00585.all (checked 5 17 263) = true := by decide +kernel
theorem c00586 : s00586.all (checked 5 17 263) = true := by decide +kernel
theorem c00587 : s00587.all (checked 5 17 269) = true := by decide +kernel
theorem c00588 : s00588.all (checked 5 17 269) = true := by decide +kernel
theorem c00589 : s00589.all (checked 5 17 269) = true := by decide +kernel
theorem c00590 : s00590.all (checked 5 17 269) = true := by decide +kernel
theorem c00591 : s00591.all (checked 5 17 269) = true := by decide +kernel
theorem c00592 : s00592.all (checked 5 17 269) = true := by decide +kernel
theorem c00593 : s00593.all (checked 5 17 269) = true := by decide +kernel
theorem c00594 : s00594.all (checked 5 17 269) = true := by decide +kernel
theorem c00595 : s00595.all (checked 5 17 269) = true := by decide +kernel
theorem c00596 : s00596.all (checked 5 17 269) = true := by decide +kernel
theorem c00597 : s00597.all (checked 5 17 269) = true := by decide +kernel
theorem c00598 : s00598.all (checked 5 17 269) = true := by decide +kernel
theorem c00599 : s00599.all (checked 5 17 269) = true := by decide +kernel
theorem c00600 : s00600.all (checked 5 17 269) = true := by decide +kernel
theorem c00601 : s00601.all (checked 5 17 269) = true := by decide +kernel
theorem c00602 : s00602.all (checked 5 17 269) = true := by decide +kernel
theorem c00603 : s00603.all (checked 5 17 269) = true := by decide +kernel
theorem c00604 : s00604.all (checked 5 17 269) = true := by decide +kernel
theorem c00605 : s00605.all (checked 5 17 269) = true := by decide +kernel
theorem c00606 : s00606.all (checked 5 17 269) = true := by decide +kernel
theorem c00607 : s00607.all (checked 5 17 269) = true := by decide +kernel
theorem c00608 : s00608.all (checked 5 17 269) = true := by decide +kernel
theorem c00609 : s00609.all (checked 5 17 269) = true := by decide +kernel
theorem c00610 : s00610.all (checked 5 17 269) = true := by decide +kernel
theorem c00611 : s00611.all (checked 5 17 269) = true := by decide +kernel
theorem c00612 : s00612.all (checked 5 17 269) = true := by decide +kernel
theorem c00613 : s00613.all (checked 5 17 269) = true := by decide +kernel
theorem c00614 : s00614.all (checked 5 17 269) = true := by decide +kernel
theorem c00615 : s00615.all (checked 5 17 269) = true := by decide +kernel
theorem c00616 : s00616.all (checked 5 17 269) = true := by decide +kernel
theorem c00617 : s00617.all (checked 5 17 269) = true := by decide +kernel
theorem c00618 : s00618.all (checked 5 17 269) = true := by decide +kernel
theorem c00619 : s00619.all (checked 5 17 269) = true := by decide +kernel
theorem c00620 : s00620.all (checked 5 17 269) = true := by decide +kernel
theorem c00621 : s00621.all (checked 5 17 269) = true := by decide +kernel
theorem c00622 : s00622.all (checked 5 17 269) = true := by decide +kernel
theorem c00623 : s00623.all (checked 5 17 269) = true := by decide +kernel
theorem c00624 : s00624.all (checked 5 17 269) = true := by decide +kernel
theorem c00625 : s00625.all (checked 5 17 269) = true := by decide +kernel
theorem c00626 : s00626.all (checked 5 17 269) = true := by decide +kernel
theorem c00627 : s00627.all (checked 5 17 269) = true := by decide +kernel
theorem c00628 : s00628.all (checked 5 17 269) = true := by decide +kernel
theorem c00629 : s00629.all (checked 5 17 277) = true := by decide +kernel
theorem c00630 : s00630.all (checked 5 17 277) = true := by decide +kernel
theorem c00631 : s00631.all (checked 5 17 277) = true := by decide +kernel
theorem c00632 : s00632.all (checked 5 17 277) = true := by decide +kernel
theorem c00633 : s00633.all (checked 5 17 277) = true := by decide +kernel
theorem c00634 : s00634.all (checked 5 17 277) = true := by decide +kernel
theorem c00635 : s00635.all (checked 5 17 277) = true := by decide +kernel
theorem c00636 : s00636.all (checked 5 17 277) = true := by decide +kernel
theorem c00637 : s00637.all (checked 5 17 277) = true := by decide +kernel
theorem c00638 : s00638.all (checked 5 17 277) = true := by decide +kernel
theorem c00639 : s00639.all (checked 5 17 277) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g001 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,263,(span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00512 SevenCheckedRows.c00512) (span_leaf SevenPrefixBounds.e00513 SevenCheckedRows.c00513)) (span_join (span_leaf SevenPrefixBounds.e00514 SevenCheckedRows.c00514) (span_leaf SevenPrefixBounds.e00515 SevenCheckedRows.c00515))) (span_join (span_join (span_leaf SevenPrefixBounds.e00516 SevenCheckedRows.c00516) (span_leaf SevenPrefixBounds.e00517 SevenCheckedRows.c00517)) (span_join (span_leaf SevenPrefixBounds.e00518 SevenCheckedRows.c00518) (span_join (span_leaf SevenPrefixBounds.e00519 SevenCheckedRows.c00519) (span_leaf SevenPrefixBounds.e00520 SevenCheckedRows.c00520))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00521 SevenCheckedRows.c00521) (span_leaf SevenPrefixBounds.e00522 SevenCheckedRows.c00522)) (span_join (span_leaf SevenPrefixBounds.e00523 SevenCheckedRows.c00523) (span_leaf SevenPrefixBounds.e00524 SevenCheckedRows.c00524))) (span_join (span_join (span_leaf SevenPrefixBounds.e00525 SevenCheckedRows.c00525) (span_leaf SevenPrefixBounds.e00526 SevenCheckedRows.c00526)) (span_join (span_leaf SevenPrefixBounds.e00527 SevenCheckedRows.c00527) (span_join (span_leaf SevenPrefixBounds.e00528 SevenCheckedRows.c00528) (span_leaf SevenPrefixBounds.e00529 SevenCheckedRows.c00529)))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00530 SevenCheckedRows.c00530) (span_leaf SevenPrefixBounds.e00531 SevenCheckedRows.c00531)) (span_join (span_leaf SevenPrefixBounds.e00532 SevenCheckedRows.c00532) (span_leaf SevenPrefixBounds.e00533 SevenCheckedRows.c00533))) (span_join (span_join (span_leaf SevenPrefixBounds.e00534 SevenCheckedRows.c00534) (span_leaf SevenPrefixBounds.e00535 SevenCheckedRows.c00535)) (span_join (span_leaf SevenPrefixBounds.e00536 SevenCheckedRows.c00536) (span_join (span_leaf SevenPrefixBounds.e00537 SevenCheckedRows.c00537) (span_leaf SevenPrefixBounds.e00538 SevenCheckedRows.c00538))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00539 SevenCheckedRows.c00539) (span_leaf SevenPrefixBounds.e00540 SevenCheckedRows.c00540)) (span_join (span_leaf SevenPrefixBounds.e00541 SevenCheckedRows.c00541) (span_join (span_leaf SevenPrefixBounds.e00542 SevenCheckedRows.c00542) (span_leaf SevenPrefixBounds.e00543 SevenCheckedRows.c00543)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00544 SevenCheckedRows.c00544) (span_leaf SevenPrefixBounds.e00545 SevenCheckedRows.c00545)) (span_join (span_leaf SevenPrefixBounds.e00546 SevenCheckedRows.c00546) (span_join (span_leaf SevenPrefixBounds.e00547 SevenCheckedRows.c00547) (span_leaf SevenPrefixBounds.e00548 SevenCheckedRows.c00548))))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00549 SevenCheckedRows.c00549) (span_leaf SevenPrefixBounds.e00550 SevenCheckedRows.c00550)) (span_join (span_leaf SevenPrefixBounds.e00551 SevenCheckedRows.c00551) (span_leaf SevenPrefixBounds.e00552 SevenCheckedRows.c00552))) (span_join (span_join (span_leaf SevenPrefixBounds.e00553 SevenCheckedRows.c00553) (span_leaf SevenPrefixBounds.e00554 SevenCheckedRows.c00554)) (span_join (span_leaf SevenPrefixBounds.e00555 SevenCheckedRows.c00555) (span_join (span_leaf SevenPrefixBounds.e00556 SevenCheckedRows.c00556) (span_leaf SevenPrefixBounds.e00557 SevenCheckedRows.c00557))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00558 SevenCheckedRows.c00558) (span_leaf SevenPrefixBounds.e00559 SevenCheckedRows.c00559)) (span_join (span_leaf SevenPrefixBounds.e00560 SevenCheckedRows.c00560) (span_join (span_leaf SevenPrefixBounds.e00561 SevenCheckedRows.c00561) (span_leaf SevenPrefixBounds.e00562 SevenCheckedRows.c00562)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00563 SevenCheckedRows.c00563) (span_leaf SevenPrefixBounds.e00564 SevenCheckedRows.c00564)) (span_join (span_leaf SevenPrefixBounds.e00565 SevenCheckedRows.c00565) (span_join (span_leaf SevenPrefixBounds.e00566 SevenCheckedRows.c00566) (span_leaf SevenPrefixBounds.e00567 SevenCheckedRows.c00567)))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00568 SevenCheckedRows.c00568) (span_leaf SevenPrefixBounds.e00569 SevenCheckedRows.c00569)) (span_join (span_leaf SevenPrefixBounds.e00570 SevenCheckedRows.c00570) (span_leaf SevenPrefixBounds.e00571 SevenCheckedRows.c00571))) (span_join (span_join (span_leaf SevenPrefixBounds.e00572 SevenCheckedRows.c00572) (span_leaf SevenPrefixBounds.e00573 SevenCheckedRows.c00573)) (span_join (span_leaf SevenPrefixBounds.e00574 SevenCheckedRows.c00574) (span_join (span_leaf SevenPrefixBounds.e00575 SevenCheckedRows.c00575) (span_leaf SevenPrefixBounds.e00576 SevenCheckedRows.c00576))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00577 SevenCheckedRows.c00577) (span_leaf SevenPrefixBounds.e00578 SevenCheckedRows.c00578)) (span_join (span_leaf SevenPrefixBounds.e00579 SevenCheckedRows.c00579) (span_join (span_leaf SevenPrefixBounds.e00580 SevenCheckedRows.c00580) (span_leaf SevenPrefixBounds.e00581 SevenCheckedRows.c00581)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00582 SevenCheckedRows.c00582) (span_leaf SevenPrefixBounds.e00583 SevenCheckedRows.c00583)) (span_join (span_leaf SevenPrefixBounds.e00584 SevenCheckedRows.c00584) (span_join (span_leaf SevenPrefixBounds.e00585 SevenCheckedRows.c00585) (span_leaf SevenPrefixBounds.e00586 SevenCheckedRows.c00586))))))))⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00640 : slice 5 17 277 6181 6437 = SevenPrefixNumbers.s00640 := by decide +kernel
theorem e00641 : slice 5 17 277 6437 6693 = SevenPrefixNumbers.s00641 := by decide +kernel
theorem e00642 : slice 5 17 277 6693 6949 = SevenPrefixNumbers.s00642 := by decide +kernel
theorem e00643 : slice 5 17 277 6949 7205 = SevenPrefixNumbers.s00643 := by decide +kernel
theorem e00644 : slice 5 17 277 7205 7461 = SevenPrefixNumbers.s00644 := by decide +kernel
theorem e00645 : slice 5 17 277 7461 7717 = SevenPrefixNumbers.s00645 := by decide +kernel
theorem e00646 : slice 5 17 277 7717 7973 = SevenPrefixNumbers.s00646 := by decide +kernel
theorem e00647 : slice 5 17 277 7973 8229 = SevenPrefixNumbers.s00647 := by decide +kernel
theorem e00648 : slice 5 17 277 8229 8485 = SevenPrefixNumbers.s00648 := by decide +kernel
theorem e00649 : slice 5 17 277 8485 8741 = SevenPrefixNumbers.s00649 := by decide +kernel
theorem e00650 : slice 5 17 277 8741 8997 = SevenPrefixNumbers.s00650 := by decide +kernel
theorem e00651 : slice 5 17 277 8997 9253 = SevenPrefixNumbers.s00651 := by decide +kernel
theorem e00652 : slice 5 17 277 9253 9509 = SevenPrefixNumbers.s00652 := by decide +kernel
theorem e00653 : slice 5 17 277 9509 9765 = SevenPrefixNumbers.s00653 := by decide +kernel
theorem e00654 : slice 5 17 277 9765 10021 = SevenPrefixNumbers.s00654 := by decide +kernel
theorem e00655 : slice 5 17 277 10021 10094 = SevenPrefixNumbers.s00655 := by decide +kernel
theorem e00656 : slice 5 17 283 2674 2930 = SevenPrefixNumbers.s00656 := by decide +kernel
theorem e00657 : slice 5 17 283 2930 3186 = SevenPrefixNumbers.s00657 := by decide +kernel
theorem e00658 : slice 5 17 283 3186 3442 = SevenPrefixNumbers.s00658 := by decide +kernel
theorem e00659 : slice 5 17 283 3442 3698 = SevenPrefixNumbers.s00659 := by decide +kernel
theorem e00660 : slice 5 17 283 3698 3954 = SevenPrefixNumbers.s00660 := by decide +kernel
theorem e00661 : slice 5 17 283 3954 4210 = SevenPrefixNumbers.s00661 := by decide +kernel
theorem e00662 : slice 5 17 283 4210 4466 = SevenPrefixNumbers.s00662 := by decide +kernel
theorem e00663 : slice 5 17 283 4466 4722 = SevenPrefixNumbers.s00663 := by decide +kernel
theorem e00664 : slice 5 17 283 4722 4978 = SevenPrefixNumbers.s00664 := by decide +kernel
theorem e00665 : slice 5 17 283 4978 5234 = SevenPrefixNumbers.s00665 := by decide +kernel
theorem e00666 : slice 5 17 283 5234 5490 = SevenPrefixNumbers.s00666 := by decide +kernel
theorem e00667 : slice 5 17 283 5490 5746 = SevenPrefixNumbers.s00667 := by decide +kernel
theorem e00668 : slice 5 17 283 5746 6002 = SevenPrefixNumbers.s00668 := by decide +kernel
theorem e00669 : slice 5 17 283 6002 6258 = SevenPrefixNumbers.s00669 := by decide +kernel
theorem e00670 : slice 5 17 283 6258 6514 = SevenPrefixNumbers.s00670 := by decide +kernel
theorem e00671 : slice 5 17 283 6514 6770 = SevenPrefixNumbers.s00671 := by decide +kernel
theorem e00672 : slice 5 17 283 6770 7026 = SevenPrefixNumbers.s00672 := by decide +kernel
theorem e00673 : slice 5 17 283 7026 7282 = SevenPrefixNumbers.s00673 := by decide +kernel
theorem e00674 : slice 5 17 283 7282 7538 = SevenPrefixNumbers.s00674 := by decide +kernel
theorem e00675 : slice 5 17 283 7538 7794 = SevenPrefixNumbers.s00675 := by decide +kernel
theorem e00676 : slice 5 17 283 7794 8022 = SevenPrefixNumbers.s00676 := by decide +kernel
theorem e00677 : slice 5 17 293 2021 2277 = SevenPrefixNumbers.s00677 := by decide +kernel
theorem e00678 : slice 5 17 293 2277 2533 = SevenPrefixNumbers.s00678 := by decide +kernel
theorem e00679 : slice 5 17 293 2533 2789 = SevenPrefixNumbers.s00679 := by decide +kernel
theorem e00680 : slice 5 17 293 2789 3045 = SevenPrefixNumbers.s00680 := by decide +kernel
theorem e00681 : slice 5 17 293 3045 3301 = SevenPrefixNumbers.s00681 := by decide +kernel
theorem e00682 : slice 5 17 293 3301 3557 = SevenPrefixNumbers.s00682 := by decide +kernel
theorem e00683 : slice 5 17 293 3557 3813 = SevenPrefixNumbers.s00683 := by decide +kernel
theorem e00684 : slice 5 17 293 3813 4069 = SevenPrefixNumbers.s00684 := by decide +kernel
theorem e00685 : slice 5 17 293 4069 4325 = SevenPrefixNumbers.s00685 := by decide +kernel
theorem e00686 : slice 5 17 293 4325 4581 = SevenPrefixNumbers.s00686 := by decide +kernel
theorem e00687 : slice 5 17 293 4581 4837 = SevenPrefixNumbers.s00687 := by decide +kernel
theorem e00688 : slice 5 17 293 4837 5093 = SevenPrefixNumbers.s00688 := by decide +kernel
theorem e00689 : slice 5 17 293 5093 5349 = SevenPrefixNumbers.s00689 := by decide +kernel
theorem e00690 : slice 5 17 293 5349 5605 = SevenPrefixNumbers.s00690 := by decide +kernel
theorem e00691 : slice 5 17 293 5605 5861 = SevenPrefixNumbers.s00691 := by decide +kernel
theorem e00692 : slice 5 17 293 5861 6061 = SevenPrefixNumbers.s00692 := by decide +kernel
theorem e00693 : slice 5 17 313 1402 1658 = SevenPrefixNumbers.s00693 := by decide +kernel
theorem e00694 : slice 5 17 313 1658 1914 = SevenPrefixNumbers.s00694 := by decide +kernel
theorem e00695 : slice 5 17 313 1914 2170 = SevenPrefixNumbers.s00695 := by decide +kernel
theorem e00696 : slice 5 17 313 2170 2426 = SevenPrefixNumbers.s00696 := by decide +kernel
theorem e00697 : slice 5 17 313 2426 2682 = SevenPrefixNumbers.s00697 := by decide +kernel
theorem e00698 : slice 5 17 313 2682 2938 = SevenPrefixNumbers.s00698 := by decide +kernel
theorem e00699 : slice 5 17 313 2938 3194 = SevenPrefixNumbers.s00699 := by decide +kernel
theorem e00700 : slice 5 17 313 3194 3450 = SevenPrefixNumbers.s00700 := by decide +kernel
theorem e00701 : slice 5 17 313 3450 3706 = SevenPrefixNumbers.s00701 := by decide +kernel
theorem e00702 : slice 5 17 313 3706 3962 = SevenPrefixNumbers.s00702 := by decide +kernel
theorem e00703 : slice 5 17 313 3962 4204 = SevenPrefixNumbers.s00703 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00640 : s00640.all (checked 5 17 277) = true := by decide +kernel
theorem c00641 : s00641.all (checked 5 17 277) = true := by decide +kernel
theorem c00642 : s00642.all (checked 5 17 277) = true := by decide +kernel
theorem c00643 : s00643.all (checked 5 17 277) = true := by decide +kernel
theorem c00644 : s00644.all (checked 5 17 277) = true := by decide +kernel
theorem c00645 : s00645.all (checked 5 17 277) = true := by decide +kernel
theorem c00646 : s00646.all (checked 5 17 277) = true := by decide +kernel
theorem c00647 : s00647.all (checked 5 17 277) = true := by decide +kernel
theorem c00648 : s00648.all (checked 5 17 277) = true := by decide +kernel
theorem c00649 : s00649.all (checked 5 17 277) = true := by decide +kernel
theorem c00650 : s00650.all (checked 5 17 277) = true := by decide +kernel
theorem c00651 : s00651.all (checked 5 17 277) = true := by decide +kernel
theorem c00652 : s00652.all (checked 5 17 277) = true := by decide +kernel
theorem c00653 : s00653.all (checked 5 17 277) = true := by decide +kernel
theorem c00654 : s00654.all (checked 5 17 277) = true := by decide +kernel
theorem c00655 : s00655.all (checked 5 17 277) = true := by decide +kernel
theorem c00656 : s00656.all (checked 5 17 283) = true := by decide +kernel
theorem c00657 : s00657.all (checked 5 17 283) = true := by decide +kernel
theorem c00658 : s00658.all (checked 5 17 283) = true := by decide +kernel
theorem c00659 : s00659.all (checked 5 17 283) = true := by decide +kernel
theorem c00660 : s00660.all (checked 5 17 283) = true := by decide +kernel
theorem c00661 : s00661.all (checked 5 17 283) = true := by decide +kernel
theorem c00662 : s00662.all (checked 5 17 283) = true := by decide +kernel
theorem c00663 : s00663.all (checked 5 17 283) = true := by decide +kernel
theorem c00664 : s00664.all (checked 5 17 283) = true := by decide +kernel
theorem c00665 : s00665.all (checked 5 17 283) = true := by decide +kernel
theorem c00666 : s00666.all (checked 5 17 283) = true := by decide +kernel
theorem c00667 : s00667.all (checked 5 17 283) = true := by decide +kernel
theorem c00668 : s00668.all (checked 5 17 283) = true := by decide +kernel
theorem c00669 : s00669.all (checked 5 17 283) = true := by decide +kernel
theorem c00670 : s00670.all (checked 5 17 283) = true := by decide +kernel
theorem c00671 : s00671.all (checked 5 17 283) = true := by decide +kernel
theorem c00672 : s00672.all (checked 5 17 283) = true := by decide +kernel
theorem c00673 : s00673.all (checked 5 17 283) = true := by decide +kernel
theorem c00674 : s00674.all (checked 5 17 283) = true := by decide +kernel
theorem c00675 : s00675.all (checked 5 17 283) = true := by decide +kernel
theorem c00676 : s00676.all (checked 5 17 283) = true := by decide +kernel
theorem c00677 : s00677.all (checked 5 17 293) = true := by decide +kernel
theorem c00678 : s00678.all (checked 5 17 293) = true := by decide +kernel
theorem c00679 : s00679.all (checked 5 17 293) = true := by decide +kernel
theorem c00680 : s00680.all (checked 5 17 293) = true := by decide +kernel
theorem c00681 : s00681.all (checked 5 17 293) = true := by decide +kernel
theorem c00682 : s00682.all (checked 5 17 293) = true := by decide +kernel
theorem c00683 : s00683.all (checked 5 17 293) = true := by decide +kernel
theorem c00684 : s00684.all (checked 5 17 293) = true := by decide +kernel
theorem c00685 : s00685.all (checked 5 17 293) = true := by decide +kernel
theorem c00686 : s00686.all (checked 5 17 293) = true := by decide +kernel
theorem c00687 : s00687.all (checked 5 17 293) = true := by decide +kernel
theorem c00688 : s00688.all (checked 5 17 293) = true := by decide +kernel
theorem c00689 : s00689.all (checked 5 17 293) = true := by decide +kernel
theorem c00690 : s00690.all (checked 5 17 293) = true := by decide +kernel
theorem c00691 : s00691.all (checked 5 17 293) = true := by decide +kernel
theorem c00692 : s00692.all (checked 5 17 293) = true := by decide +kernel
theorem c00693 : s00693.all (checked 5 17 313) = true := by decide +kernel
theorem c00694 : s00694.all (checked 5 17 313) = true := by decide +kernel
theorem c00695 : s00695.all (checked 5 17 313) = true := by decide +kernel
theorem c00696 : s00696.all (checked 5 17 313) = true := by decide +kernel
theorem c00697 : s00697.all (checked 5 17 313) = true := by decide +kernel
theorem c00698 : s00698.all (checked 5 17 313) = true := by decide +kernel
theorem c00699 : s00699.all (checked 5 17 313) = true := by decide +kernel
theorem c00700 : s00700.all (checked 5 17 313) = true := by decide +kernel
theorem c00701 : s00701.all (checked 5 17 313) = true := by decide +kernel
theorem c00702 : s00702.all (checked 5 17 313) = true := by decide +kernel
theorem c00703 : s00703.all (checked 5 17 313) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g002 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,269,(span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00587 SevenCheckedRows.c00587) (span_leaf SevenPrefixBounds.e00588 SevenCheckedRows.c00588)) (span_join (span_leaf SevenPrefixBounds.e00589 SevenCheckedRows.c00589) (span_join (span_leaf SevenPrefixBounds.e00590 SevenCheckedRows.c00590) (span_leaf SevenPrefixBounds.e00591 SevenCheckedRows.c00591)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00592 SevenCheckedRows.c00592) (span_leaf SevenPrefixBounds.e00593 SevenCheckedRows.c00593)) (span_join (span_leaf SevenPrefixBounds.e00594 SevenCheckedRows.c00594) (span_join (span_leaf SevenPrefixBounds.e00595 SevenCheckedRows.c00595) (span_leaf SevenPrefixBounds.e00596 SevenCheckedRows.c00596))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00597 SevenCheckedRows.c00597) (span_leaf SevenPrefixBounds.e00598 SevenCheckedRows.c00598)) (span_join (span_leaf SevenPrefixBounds.e00599 SevenCheckedRows.c00599) (span_join (span_leaf SevenPrefixBounds.e00600 SevenCheckedRows.c00600) (span_leaf SevenPrefixBounds.e00601 SevenCheckedRows.c00601)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00602 SevenCheckedRows.c00602) (span_join (span_leaf SevenPrefixBounds.e00603 SevenCheckedRows.c00603) (span_leaf SevenPrefixBounds.e00604 SevenCheckedRows.c00604))) (span_join (span_leaf SevenPrefixBounds.e00605 SevenCheckedRows.c00605) (span_join (span_leaf SevenPrefixBounds.e00606 SevenCheckedRows.c00606) (span_leaf SevenPrefixBounds.e00607 SevenCheckedRows.c00607)))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00608 SevenCheckedRows.c00608) (span_leaf SevenPrefixBounds.e00609 SevenCheckedRows.c00609)) (span_join (span_leaf SevenPrefixBounds.e00610 SevenCheckedRows.c00610) (span_join (span_leaf SevenPrefixBounds.e00611 SevenCheckedRows.c00611) (span_leaf SevenPrefixBounds.e00612 SevenCheckedRows.c00612)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00613 SevenCheckedRows.c00613) (span_leaf SevenPrefixBounds.e00614 SevenCheckedRows.c00614)) (span_join (span_leaf SevenPrefixBounds.e00615 SevenCheckedRows.c00615) (span_join (span_leaf SevenPrefixBounds.e00616 SevenCheckedRows.c00616) (span_leaf SevenPrefixBounds.e00617 SevenCheckedRows.c00617))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00618 SevenCheckedRows.c00618) (span_leaf SevenPrefixBounds.e00619 SevenCheckedRows.c00619)) (span_join (span_leaf SevenPrefixBounds.e00620 SevenCheckedRows.c00620) (span_join (span_leaf SevenPrefixBounds.e00621 SevenCheckedRows.c00621) (span_leaf SevenPrefixBounds.e00622 SevenCheckedRows.c00622)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00623 SevenCheckedRows.c00623) (span_join (span_leaf SevenPrefixBounds.e00624 SevenCheckedRows.c00624) (span_leaf SevenPrefixBounds.e00625 SevenCheckedRows.c00625))) (span_join (span_leaf SevenPrefixBounds.e00626 SevenCheckedRows.c00626) (span_join (span_leaf SevenPrefixBounds.e00627 SevenCheckedRows.c00627) (span_leaf SevenPrefixBounds.e00628 SevenCheckedRows.c00628)))))))⟩
def g003 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,277,(span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00629 SevenCheckedRows.c00629) (span_join (span_leaf SevenPrefixBounds.e00630 SevenCheckedRows.c00630) (span_leaf SevenPrefixBounds.e00631 SevenCheckedRows.c00631))) (span_join (span_leaf SevenPrefixBounds.e00632 SevenCheckedRows.c00632) (span_join (span_leaf SevenPrefixBounds.e00633 SevenCheckedRows.c00633) (span_leaf SevenPrefixBounds.e00634 SevenCheckedRows.c00634)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00635 SevenCheckedRows.c00635) (span_join (span_leaf SevenPrefixBounds.e00636 SevenCheckedRows.c00636) (span_leaf SevenPrefixBounds.e00637 SevenCheckedRows.c00637))) (span_join (span_join (span_leaf SevenPrefixBounds.e00638 SevenCheckedRows.c00638) (span_leaf SevenPrefixBounds.e00639 SevenCheckedRows.c00639)) (span_join (span_leaf SevenPrefixBounds.e00640 SevenCheckedRows.c00640) (span_leaf SevenPrefixBounds.e00641 SevenCheckedRows.c00641))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00642 SevenCheckedRows.c00642) (span_join (span_leaf SevenPrefixBounds.e00643 SevenCheckedRows.c00643) (span_leaf SevenPrefixBounds.e00644 SevenCheckedRows.c00644))) (span_join (span_join (span_leaf SevenPrefixBounds.e00645 SevenCheckedRows.c00645) (span_leaf SevenPrefixBounds.e00646 SevenCheckedRows.c00646)) (span_join (span_leaf SevenPrefixBounds.e00647 SevenCheckedRows.c00647) (span_leaf SevenPrefixBounds.e00648 SevenCheckedRows.c00648)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00649 SevenCheckedRows.c00649) (span_join (span_leaf SevenPrefixBounds.e00650 SevenCheckedRows.c00650) (span_leaf SevenPrefixBounds.e00651 SevenCheckedRows.c00651))) (span_join (span_join (span_leaf SevenPrefixBounds.e00652 SevenCheckedRows.c00652) (span_leaf SevenPrefixBounds.e00653 SevenCheckedRows.c00653)) (span_join (span_leaf SevenPrefixBounds.e00654 SevenCheckedRows.c00654) (span_leaf SevenPrefixBounds.e00655 SevenCheckedRows.c00655))))))⟩
def g004 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,283,(span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00656 SevenCheckedRows.c00656) (span_leaf SevenPrefixBounds.e00657 SevenCheckedRows.c00657)) (span_join (span_leaf SevenPrefixBounds.e00658 SevenCheckedRows.c00658) (span_join (span_leaf SevenPrefixBounds.e00659 SevenCheckedRows.c00659) (span_leaf SevenPrefixBounds.e00660 SevenCheckedRows.c00660)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00661 SevenCheckedRows.c00661) (span_leaf SevenPrefixBounds.e00662 SevenCheckedRows.c00662)) (span_join (span_leaf SevenPrefixBounds.e00663 SevenCheckedRows.c00663) (span_join (span_leaf SevenPrefixBounds.e00664 SevenCheckedRows.c00664) (span_leaf SevenPrefixBounds.e00665 SevenCheckedRows.c00665))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00666 SevenCheckedRows.c00666) (span_leaf SevenPrefixBounds.e00667 SevenCheckedRows.c00667)) (span_join (span_leaf SevenPrefixBounds.e00668 SevenCheckedRows.c00668) (span_join (span_leaf SevenPrefixBounds.e00669 SevenCheckedRows.c00669) (span_leaf SevenPrefixBounds.e00670 SevenCheckedRows.c00670)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00671 SevenCheckedRows.c00671) (span_join (span_leaf SevenPrefixBounds.e00672 SevenCheckedRows.c00672) (span_leaf SevenPrefixBounds.e00673 SevenCheckedRows.c00673))) (span_join (span_leaf SevenPrefixBounds.e00674 SevenCheckedRows.c00674) (span_join (span_leaf SevenPrefixBounds.e00675 SevenCheckedRows.c00675) (span_leaf SevenPrefixBounds.e00676 SevenCheckedRows.c00676))))))⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00704 : slice 5 17 317 1327 1583 = SevenPrefixNumbers.s00704 := by decide +kernel
theorem e00705 : slice 5 17 317 1583 1839 = SevenPrefixNumbers.s00705 := by decide +kernel
theorem e00706 : slice 5 17 317 1839 2095 = SevenPrefixNumbers.s00706 := by decide +kernel
theorem e00707 : slice 5 17 317 2095 2351 = SevenPrefixNumbers.s00707 := by decide +kernel
theorem e00708 : slice 5 17 317 2351 2607 = SevenPrefixNumbers.s00708 := by decide +kernel
theorem e00709 : slice 5 17 317 2607 2863 = SevenPrefixNumbers.s00709 := by decide +kernel
theorem e00710 : slice 5 17 317 2863 3119 = SevenPrefixNumbers.s00710 := by decide +kernel
theorem e00711 : slice 5 17 317 3119 3375 = SevenPrefixNumbers.s00711 := by decide +kernel
theorem e00712 : slice 5 17 317 3375 3631 = SevenPrefixNumbers.s00712 := by decide +kernel
theorem e00713 : slice 5 17 317 3631 3887 = SevenPrefixNumbers.s00713 := by decide +kernel
theorem e00714 : slice 5 17 317 3887 3979 = SevenPrefixNumbers.s00714 := by decide +kernel
theorem e00715 : slice 5 17 337 1062 1318 = SevenPrefixNumbers.s00715 := by decide +kernel
theorem e00716 : slice 5 17 337 1318 1574 = SevenPrefixNumbers.s00716 := by decide +kernel
theorem e00717 : slice 5 17 337 1574 1830 = SevenPrefixNumbers.s00717 := by decide +kernel
theorem e00718 : slice 5 17 337 1830 2086 = SevenPrefixNumbers.s00718 := by decide +kernel
theorem e00719 : slice 5 17 337 2086 2342 = SevenPrefixNumbers.s00719 := by decide +kernel
theorem e00720 : slice 5 17 337 2342 2598 = SevenPrefixNumbers.s00720 := by decide +kernel
theorem e00721 : slice 5 17 337 2598 2854 = SevenPrefixNumbers.s00721 := by decide +kernel
theorem e00722 : slice 5 17 337 2854 3110 = SevenPrefixNumbers.s00722 := by decide +kernel
theorem e00723 : slice 5 17 337 3110 3186 = SevenPrefixNumbers.s00723 := by decide +kernel
theorem e00724 : slice 5 17 347 974 1230 = SevenPrefixNumbers.s00724 := by decide +kernel
theorem e00725 : slice 5 17 347 1230 1486 = SevenPrefixNumbers.s00725 := by decide +kernel
theorem e00726 : slice 5 17 347 1486 1742 = SevenPrefixNumbers.s00726 := by decide +kernel
theorem e00727 : slice 5 17 347 1742 1998 = SevenPrefixNumbers.s00727 := by decide +kernel
theorem e00728 : slice 5 17 347 1998 2254 = SevenPrefixNumbers.s00728 := by decide +kernel
theorem e00729 : slice 5 17 347 2254 2510 = SevenPrefixNumbers.s00729 := by decide +kernel
theorem e00730 : slice 5 17 347 2510 2766 = SevenPrefixNumbers.s00730 := by decide +kernel
theorem e00731 : slice 5 17 347 2766 2921 = SevenPrefixNumbers.s00731 := by decide +kernel
theorem e00732 : slice 5 17 349 958 1214 = SevenPrefixNumbers.s00732 := by decide +kernel
theorem e00733 : slice 5 17 349 1214 1470 = SevenPrefixNumbers.s00733 := by decide +kernel
theorem e00734 : slice 5 17 349 1470 1726 = SevenPrefixNumbers.s00734 := by decide +kernel
theorem e00735 : slice 5 17 349 1726 1982 = SevenPrefixNumbers.s00735 := by decide +kernel
theorem e00736 : slice 5 17 349 1982 2238 = SevenPrefixNumbers.s00736 := by decide +kernel
theorem e00737 : slice 5 17 349 2238 2494 = SevenPrefixNumbers.s00737 := by decide +kernel
theorem e00738 : slice 5 17 349 2494 2750 = SevenPrefixNumbers.s00738 := by decide +kernel
theorem e00739 : slice 5 17 349 2750 2874 = SevenPrefixNumbers.s00739 := by decide +kernel
theorem e00740 : slice 5 17 353 929 1185 = SevenPrefixNumbers.s00740 := by decide +kernel
theorem e00741 : slice 5 17 353 1185 1441 = SevenPrefixNumbers.s00741 := by decide +kernel
theorem e00742 : slice 5 17 353 1441 1697 = SevenPrefixNumbers.s00742 := by decide +kernel
theorem e00743 : slice 5 17 353 1697 1953 = SevenPrefixNumbers.s00743 := by decide +kernel
theorem e00744 : slice 5 17 353 1953 2209 = SevenPrefixNumbers.s00744 := by decide +kernel
theorem e00745 : slice 5 17 353 2209 2465 = SevenPrefixNumbers.s00745 := by decide +kernel
theorem e00746 : slice 5 17 353 2465 2721 = SevenPrefixNumbers.s00746 := by decide +kernel
theorem e00747 : slice 5 17 353 2721 2787 = SevenPrefixNumbers.s00747 := by decide +kernel
theorem e00748 : slice 5 17 359 890 1146 = SevenPrefixNumbers.s00748 := by decide +kernel
theorem e00749 : slice 5 17 359 1146 1402 = SevenPrefixNumbers.s00749 := by decide +kernel
theorem e00750 : slice 5 17 359 1402 1658 = SevenPrefixNumbers.s00750 := by decide +kernel
theorem e00751 : slice 5 17 359 1658 1914 = SevenPrefixNumbers.s00751 := by decide +kernel
theorem e00752 : slice 5 17 359 1914 2170 = SevenPrefixNumbers.s00752 := by decide +kernel
theorem e00753 : slice 5 17 359 2170 2426 = SevenPrefixNumbers.s00753 := by decide +kernel
theorem e00754 : slice 5 17 359 2426 2670 = SevenPrefixNumbers.s00754 := by decide +kernel
theorem e00755 : slice 5 17 367 845 1101 = SevenPrefixNumbers.s00755 := by decide +kernel
theorem e00756 : slice 5 17 367 1101 1357 = SevenPrefixNumbers.s00756 := by decide +kernel
theorem e00757 : slice 5 17 367 1357 1613 = SevenPrefixNumbers.s00757 := by decide +kernel
theorem e00758 : slice 5 17 367 1613 1869 = SevenPrefixNumbers.s00758 := by decide +kernel
theorem e00759 : slice 5 17 367 1869 2125 = SevenPrefixNumbers.s00759 := by decide +kernel
theorem e00760 : slice 5 17 367 2125 2381 = SevenPrefixNumbers.s00760 := by decide +kernel
theorem e00761 : slice 5 17 367 2381 2533 = SevenPrefixNumbers.s00761 := by decide +kernel
theorem e00762 : slice 5 17 373 814 1070 = SevenPrefixNumbers.s00762 := by decide +kernel
theorem e00763 : slice 5 17 373 1070 1326 = SevenPrefixNumbers.s00763 := by decide +kernel
theorem e00764 : slice 5 17 373 1326 1582 = SevenPrefixNumbers.s00764 := by decide +kernel
theorem e00765 : slice 5 17 373 1582 1838 = SevenPrefixNumbers.s00765 := by decide +kernel
theorem e00766 : slice 5 17 373 1838 2094 = SevenPrefixNumbers.s00766 := by decide +kernel
theorem e00767 : slice 5 17 373 2094 2350 = SevenPrefixNumbers.s00767 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00768 : slice 5 17 373 2350 2442 = SevenPrefixNumbers.s00768 := by decide +kernel
theorem e00769 : slice 5 17 379 787 1043 = SevenPrefixNumbers.s00769 := by decide +kernel
theorem e00770 : slice 5 17 379 1043 1299 = SevenPrefixNumbers.s00770 := by decide +kernel
theorem e00771 : slice 5 17 379 1299 1555 = SevenPrefixNumbers.s00771 := by decide +kernel
theorem e00772 : slice 5 17 379 1555 1811 = SevenPrefixNumbers.s00772 := by decide +kernel
theorem e00773 : slice 5 17 379 1811 2067 = SevenPrefixNumbers.s00773 := by decide +kernel
theorem e00774 : slice 5 17 379 2067 2323 = SevenPrefixNumbers.s00774 := by decide +kernel
theorem e00775 : slice 5 17 379 2323 2361 = SevenPrefixNumbers.s00775 := by decide +kernel
theorem e00776 : slice 5 17 383 771 1027 = SevenPrefixNumbers.s00776 := by decide +kernel
theorem e00777 : slice 5 17 383 1027 1283 = SevenPrefixNumbers.s00777 := by decide +kernel
theorem e00778 : slice 5 17 383 1283 1539 = SevenPrefixNumbers.s00778 := by decide +kernel
theorem e00779 : slice 5 17 383 1539 1795 = SevenPrefixNumbers.s00779 := by decide +kernel
theorem e00780 : slice 5 17 383 1795 2051 = SevenPrefixNumbers.s00780 := by decide +kernel
theorem e00781 : slice 5 17 383 2051 2307 = SevenPrefixNumbers.s00781 := by decide +kernel
theorem e00782 : slice 5 17 383 2307 2311 = SevenPrefixNumbers.s00782 := by decide +kernel
theorem e00783 : slice 5 17 389 747 1003 = SevenPrefixNumbers.s00783 := by decide +kernel
theorem e00784 : slice 5 17 389 1003 1259 = SevenPrefixNumbers.s00784 := by decide +kernel
theorem e00785 : slice 5 17 389 1259 1515 = SevenPrefixNumbers.s00785 := by decide +kernel
theorem e00786 : slice 5 17 389 1515 1771 = SevenPrefixNumbers.s00786 := by decide +kernel
theorem e00787 : slice 5 17 389 1771 2027 = SevenPrefixNumbers.s00787 := by decide +kernel
theorem e00788 : slice 5 17 389 2027 2241 = SevenPrefixNumbers.s00788 := by decide +kernel
theorem e00789 : slice 5 17 397 719 975 = SevenPrefixNumbers.s00789 := by decide +kernel
theorem e00790 : slice 5 17 397 975 1231 = SevenPrefixNumbers.s00790 := by decide +kernel
theorem e00791 : slice 5 17 397 1231 1487 = SevenPrefixNumbers.s00791 := by decide +kernel
theorem e00792 : slice 5 17 397 1487 1743 = SevenPrefixNumbers.s00792 := by decide +kernel
theorem e00793 : slice 5 17 397 1743 1999 = SevenPrefixNumbers.s00793 := by decide +kernel
theorem e00794 : slice 5 17 397 1999 2157 = SevenPrefixNumbers.s00794 := by decide +kernel
theorem e00795 : slice 5 17 419 657 913 = SevenPrefixNumbers.s00795 := by decide +kernel
theorem e00796 : slice 5 17 419 913 1169 = SevenPrefixNumbers.s00796 := by decide +kernel
theorem e00797 : slice 5 17 419 1169 1425 = SevenPrefixNumbers.s00797 := by decide +kernel
theorem e00798 : slice 5 17 419 1425 1681 = SevenPrefixNumbers.s00798 := by decide +kernel
theorem e00799 : slice 5 17 419 1681 1937 = SevenPrefixNumbers.s00799 := by decide +kernel
theorem e00800 : slice 5 17 419 1937 1970 = SevenPrefixNumbers.s00800 := by decide +kernel
theorem e00801 : slice 5 17 433 625 881 = SevenPrefixNumbers.s00801 := by decide +kernel
theorem e00802 : slice 5 17 433 881 1137 = SevenPrefixNumbers.s00802 := by decide +kernel
theorem e00803 : slice 5 17 433 1137 1393 = SevenPrefixNumbers.s00803 := by decide +kernel
theorem e00804 : slice 5 17 433 1393 1649 = SevenPrefixNumbers.s00804 := by decide +kernel
theorem e00805 : slice 5 17 433 1649 1875 = SevenPrefixNumbers.s00805 := by decide +kernel
theorem e00806 : slice 5 17 439 613 869 = SevenPrefixNumbers.s00806 := by decide +kernel
theorem e00807 : slice 5 17 439 869 1125 = SevenPrefixNumbers.s00807 := by decide +kernel
theorem e00808 : slice 5 17 439 1125 1381 = SevenPrefixNumbers.s00808 := by decide +kernel
theorem e00809 : slice 5 17 439 1381 1637 = SevenPrefixNumbers.s00809 := by decide +kernel
theorem e00810 : slice 5 17 439 1637 1839 = SevenPrefixNumbers.s00810 := by decide +kernel
theorem e00811 : slice 5 17 449 595 851 = SevenPrefixNumbers.s00811 := by decide +kernel
theorem e00812 : slice 5 17 449 851 1107 = SevenPrefixNumbers.s00812 := by decide +kernel
theorem e00813 : slice 5 17 449 1107 1363 = SevenPrefixNumbers.s00813 := by decide +kernel
theorem e00814 : slice 5 17 449 1363 1619 = SevenPrefixNumbers.s00814 := by decide +kernel
theorem e00815 : slice 5 17 449 1619 1783 = SevenPrefixNumbers.s00815 := by decide +kernel
theorem e00816 : slice 5 17 457 581 837 = SevenPrefixNumbers.s00816 := by decide +kernel
theorem e00817 : slice 5 17 457 837 1093 = SevenPrefixNumbers.s00817 := by decide +kernel
theorem e00818 : slice 5 17 457 1093 1349 = SevenPrefixNumbers.s00818 := by decide +kernel
theorem e00819 : slice 5 17 457 1349 1605 = SevenPrefixNumbers.s00819 := by decide +kernel
theorem e00820 : slice 5 17 457 1605 1743 = SevenPrefixNumbers.s00820 := by decide +kernel
theorem e00821 : slice 5 17 463 572 828 = SevenPrefixNumbers.s00821 := by decide +kernel
theorem e00822 : slice 5 17 463 828 1084 = SevenPrefixNumbers.s00822 := by decide +kernel
theorem e00823 : slice 5 17 463 1084 1340 = SevenPrefixNumbers.s00823 := by decide +kernel
theorem e00824 : slice 5 17 463 1340 1596 = SevenPrefixNumbers.s00824 := by decide +kernel
theorem e00825 : slice 5 17 463 1596 1715 = SevenPrefixNumbers.s00825 := by decide +kernel
theorem e00826 : slice 5 17 467 566 822 = SevenPrefixNumbers.s00826 := by decide +kernel
theorem e00827 : slice 5 17 467 822 1078 = SevenPrefixNumbers.s00827 := by decide +kernel
theorem e00828 : slice 5 17 467 1078 1334 = SevenPrefixNumbers.s00828 := by decide +kernel
theorem e00829 : slice 5 17 467 1334 1590 = SevenPrefixNumbers.s00829 := by decide +kernel
theorem e00830 : slice 5 17 467 1590 1697 = SevenPrefixNumbers.s00830 := by decide +kernel
theorem e00831 : slice 5 17 479 549 805 = SevenPrefixNumbers.s00831 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00704 : s00704.all (checked 5 17 317) = true := by decide +kernel
theorem c00705 : s00705.all (checked 5 17 317) = true := by decide +kernel
theorem c00706 : s00706.all (checked 5 17 317) = true := by decide +kernel
theorem c00707 : s00707.all (checked 5 17 317) = true := by decide +kernel
theorem c00708 : s00708.all (checked 5 17 317) = true := by decide +kernel
theorem c00709 : s00709.all (checked 5 17 317) = true := by decide +kernel
theorem c00710 : s00710.all (checked 5 17 317) = true := by decide +kernel
theorem c00711 : s00711.all (checked 5 17 317) = true := by decide +kernel
theorem c00712 : s00712.all (checked 5 17 317) = true := by decide +kernel
theorem c00713 : s00713.all (checked 5 17 317) = true := by decide +kernel
theorem c00714 : s00714.all (checked 5 17 317) = true := by decide +kernel
theorem c00715 : s00715.all (checked 5 17 337) = true := by decide +kernel
theorem c00716 : s00716.all (checked 5 17 337) = true := by decide +kernel
theorem c00717 : s00717.all (checked 5 17 337) = true := by decide +kernel
theorem c00718 : s00718.all (checked 5 17 337) = true := by decide +kernel
theorem c00719 : s00719.all (checked 5 17 337) = true := by decide +kernel
theorem c00720 : s00720.all (checked 5 17 337) = true := by decide +kernel
theorem c00721 : s00721.all (checked 5 17 337) = true := by decide +kernel
theorem c00722 : s00722.all (checked 5 17 337) = true := by decide +kernel
theorem c00723 : s00723.all (checked 5 17 337) = true := by decide +kernel
theorem c00724 : s00724.all (checked 5 17 347) = true := by decide +kernel
theorem c00725 : s00725.all (checked 5 17 347) = true := by decide +kernel
theorem c00726 : s00726.all (checked 5 17 347) = true := by decide +kernel
theorem c00727 : s00727.all (checked 5 17 347) = true := by decide +kernel
theorem c00728 : s00728.all (checked 5 17 347) = true := by decide +kernel
theorem c00729 : s00729.all (checked 5 17 347) = true := by decide +kernel
theorem c00730 : s00730.all (checked 5 17 347) = true := by decide +kernel
theorem c00731 : s00731.all (checked 5 17 347) = true := by decide +kernel
theorem c00732 : s00732.all (checked 5 17 349) = true := by decide +kernel
theorem c00733 : s00733.all (checked 5 17 349) = true := by decide +kernel
theorem c00734 : s00734.all (checked 5 17 349) = true := by decide +kernel
theorem c00735 : s00735.all (checked 5 17 349) = true := by decide +kernel
theorem c00736 : s00736.all (checked 5 17 349) = true := by decide +kernel
theorem c00737 : s00737.all (checked 5 17 349) = true := by decide +kernel
theorem c00738 : s00738.all (checked 5 17 349) = true := by decide +kernel
theorem c00739 : s00739.all (checked 5 17 349) = true := by decide +kernel
theorem c00740 : s00740.all (checked 5 17 353) = true := by decide +kernel
theorem c00741 : s00741.all (checked 5 17 353) = true := by decide +kernel
theorem c00742 : s00742.all (checked 5 17 353) = true := by decide +kernel
theorem c00743 : s00743.all (checked 5 17 353) = true := by decide +kernel
theorem c00744 : s00744.all (checked 5 17 353) = true := by decide +kernel
theorem c00745 : s00745.all (checked 5 17 353) = true := by decide +kernel
theorem c00746 : s00746.all (checked 5 17 353) = true := by decide +kernel
theorem c00747 : s00747.all (checked 5 17 353) = true := by decide +kernel
theorem c00748 : s00748.all (checked 5 17 359) = true := by decide +kernel
theorem c00749 : s00749.all (checked 5 17 359) = true := by decide +kernel
theorem c00750 : s00750.all (checked 5 17 359) = true := by decide +kernel
theorem c00751 : s00751.all (checked 5 17 359) = true := by decide +kernel
theorem c00752 : s00752.all (checked 5 17 359) = true := by decide +kernel
theorem c00753 : s00753.all (checked 5 17 359) = true := by decide +kernel
theorem c00754 : s00754.all (checked 5 17 359) = true := by decide +kernel
theorem c00755 : s00755.all (checked 5 17 367) = true := by decide +kernel
theorem c00756 : s00756.all (checked 5 17 367) = true := by decide +kernel
theorem c00757 : s00757.all (checked 5 17 367) = true := by decide +kernel
theorem c00758 : s00758.all (checked 5 17 367) = true := by decide +kernel
theorem c00759 : s00759.all (checked 5 17 367) = true := by decide +kernel
theorem c00760 : s00760.all (checked 5 17 367) = true := by decide +kernel
theorem c00761 : s00761.all (checked 5 17 367) = true := by decide +kernel
theorem c00762 : s00762.all (checked 5 17 373) = true := by decide +kernel
theorem c00763 : s00763.all (checked 5 17 373) = true := by decide +kernel
theorem c00764 : s00764.all (checked 5 17 373) = true := by decide +kernel
theorem c00765 : s00765.all (checked 5 17 373) = true := by decide +kernel
theorem c00766 : s00766.all (checked 5 17 373) = true := by decide +kernel
theorem c00767 : s00767.all (checked 5 17 373) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00768 : s00768.all (checked 5 17 373) = true := by decide +kernel
theorem c00769 : s00769.all (checked 5 17 379) = true := by decide +kernel
theorem c00770 : s00770.all (checked 5 17 379) = true := by decide +kernel
theorem c00771 : s00771.all (checked 5 17 379) = true := by decide +kernel
theorem c00772 : s00772.all (checked 5 17 379) = true := by decide +kernel
theorem c00773 : s00773.all (checked 5 17 379) = true := by decide +kernel
theorem c00774 : s00774.all (checked 5 17 379) = true := by decide +kernel
theorem c00775 : s00775.all (checked 5 17 379) = true := by decide +kernel
theorem c00776 : s00776.all (checked 5 17 383) = true := by decide +kernel
theorem c00777 : s00777.all (checked 5 17 383) = true := by decide +kernel
theorem c00778 : s00778.all (checked 5 17 383) = true := by decide +kernel
theorem c00779 : s00779.all (checked 5 17 383) = true := by decide +kernel
theorem c00780 : s00780.all (checked 5 17 383) = true := by decide +kernel
theorem c00781 : s00781.all (checked 5 17 383) = true := by decide +kernel
theorem c00783 : s00783.all (checked 5 17 389) = true := by decide +kernel
theorem c00784 : s00784.all (checked 5 17 389) = true := by decide +kernel
theorem c00785 : s00785.all (checked 5 17 389) = true := by decide +kernel
theorem c00786 : s00786.all (checked 5 17 389) = true := by decide +kernel
theorem c00787 : s00787.all (checked 5 17 389) = true := by decide +kernel
theorem c00788 : s00788.all (checked 5 17 389) = true := by decide +kernel
theorem c00789 : s00789.all (checked 5 17 397) = true := by decide +kernel
theorem c00790 : s00790.all (checked 5 17 397) = true := by decide +kernel
theorem c00791 : s00791.all (checked 5 17 397) = true := by decide +kernel
theorem c00792 : s00792.all (checked 5 17 397) = true := by decide +kernel
theorem c00793 : s00793.all (checked 5 17 397) = true := by decide +kernel
theorem c00794 : s00794.all (checked 5 17 397) = true := by decide +kernel
theorem c00795 : s00795.all (checked 5 17 419) = true := by decide +kernel
theorem c00796 : s00796.all (checked 5 17 419) = true := by decide +kernel
theorem c00797 : s00797.all (checked 5 17 419) = true := by decide +kernel
theorem c00798 : s00798.all (checked 5 17 419) = true := by decide +kernel
theorem c00799 : s00799.all (checked 5 17 419) = true := by decide +kernel
theorem c00800 : s00800.all (checked 5 17 419) = true := by decide +kernel
theorem c00801 : s00801.all (checked 5 17 433) = true := by decide +kernel
theorem c00802 : s00802.all (checked 5 17 433) = true := by decide +kernel
theorem c00803 : s00803.all (checked 5 17 433) = true := by decide +kernel
theorem c00804 : s00804.all (checked 5 17 433) = true := by decide +kernel
theorem c00805 : s00805.all (checked 5 17 433) = true := by decide +kernel
theorem c00806 : s00806.all (checked 5 17 439) = true := by decide +kernel
theorem c00807 : s00807.all (checked 5 17 439) = true := by decide +kernel
theorem c00808 : s00808.all (checked 5 17 439) = true := by decide +kernel
theorem c00809 : s00809.all (checked 5 17 439) = true := by decide +kernel
theorem c00810 : s00810.all (checked 5 17 439) = true := by decide +kernel
theorem c00811 : s00811.all (checked 5 17 449) = true := by decide +kernel
theorem c00812 : s00812.all (checked 5 17 449) = true := by decide +kernel
theorem c00813 : s00813.all (checked 5 17 449) = true := by decide +kernel
theorem c00814 : s00814.all (checked 5 17 449) = true := by decide +kernel
theorem c00815 : s00815.all (checked 5 17 449) = true := by decide +kernel
theorem c00816 : s00816.all (checked 5 17 457) = true := by decide +kernel
theorem c00817 : s00817.all (checked 5 17 457) = true := by decide +kernel
theorem c00818 : s00818.all (checked 5 17 457) = true := by decide +kernel
theorem c00819 : s00819.all (checked 5 17 457) = true := by decide +kernel
theorem c00820 : s00820.all (checked 5 17 457) = true := by decide +kernel
theorem c00821 : s00821.all (checked 5 17 463) = true := by decide +kernel
theorem c00822 : s00822.all (checked 5 17 463) = true := by decide +kernel
theorem c00823 : s00823.all (checked 5 17 463) = true := by decide +kernel
theorem c00824 : s00824.all (checked 5 17 463) = true := by decide +kernel
theorem c00825 : s00825.all (checked 5 17 463) = true := by decide +kernel
theorem c00826 : s00826.all (checked 5 17 467) = true := by decide +kernel
theorem c00827 : s00827.all (checked 5 17 467) = true := by decide +kernel
theorem c00828 : s00828.all (checked 5 17 467) = true := by decide +kernel
theorem c00829 : s00829.all (checked 5 17 467) = true := by decide +kernel
theorem c00830 : s00830.all (checked 5 17 467) = true := by decide +kernel
theorem c00831 : s00831.all (checked 5 17 479) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g005 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,293,(span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00677 SevenCheckedRows.c00677) (span_leaf SevenPrefixBounds.e00678 SevenCheckedRows.c00678)) (span_join (span_leaf SevenPrefixBounds.e00679 SevenCheckedRows.c00679) (span_leaf SevenPrefixBounds.e00680 SevenCheckedRows.c00680))) (span_join (span_join (span_leaf SevenPrefixBounds.e00681 SevenCheckedRows.c00681) (span_leaf SevenPrefixBounds.e00682 SevenCheckedRows.c00682)) (span_join (span_leaf SevenPrefixBounds.e00683 SevenCheckedRows.c00683) (span_leaf SevenPrefixBounds.e00684 SevenCheckedRows.c00684)))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00685 SevenCheckedRows.c00685) (span_leaf SevenPrefixBounds.e00686 SevenCheckedRows.c00686)) (span_join (span_leaf SevenPrefixBounds.e00687 SevenCheckedRows.c00687) (span_leaf SevenPrefixBounds.e00688 SevenCheckedRows.c00688))) (span_join (span_join (span_leaf SevenPrefixBounds.e00689 SevenCheckedRows.c00689) (span_leaf SevenPrefixBounds.e00690 SevenCheckedRows.c00690)) (span_join (span_leaf SevenPrefixBounds.e00691 SevenCheckedRows.c00691) (span_leaf SevenPrefixBounds.e00692 SevenCheckedRows.c00692)))))⟩
def g006 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,313,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00693 SevenCheckedRows.c00693) (span_leaf SevenPrefixBounds.e00694 SevenCheckedRows.c00694)) (span_join (span_leaf SevenPrefixBounds.e00695 SevenCheckedRows.c00695) (span_join (span_leaf SevenPrefixBounds.e00696 SevenCheckedRows.c00696) (span_leaf SevenPrefixBounds.e00697 SevenCheckedRows.c00697)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00698 SevenCheckedRows.c00698) (span_join (span_leaf SevenPrefixBounds.e00699 SevenCheckedRows.c00699) (span_leaf SevenPrefixBounds.e00700 SevenCheckedRows.c00700))) (span_join (span_leaf SevenPrefixBounds.e00701 SevenCheckedRows.c00701) (span_join (span_leaf SevenPrefixBounds.e00702 SevenCheckedRows.c00702) (span_leaf SevenPrefixBounds.e00703 SevenCheckedRows.c00703)))))⟩
def g007 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,317,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00704 SevenCheckedRows.c00704) (span_leaf SevenPrefixBounds.e00705 SevenCheckedRows.c00705)) (span_join (span_leaf SevenPrefixBounds.e00706 SevenCheckedRows.c00706) (span_join (span_leaf SevenPrefixBounds.e00707 SevenCheckedRows.c00707) (span_leaf SevenPrefixBounds.e00708 SevenCheckedRows.c00708)))) (span_join (span_join (span_leaf SevenPrefixBounds.e00709 SevenCheckedRows.c00709) (span_join (span_leaf SevenPrefixBounds.e00710 SevenCheckedRows.c00710) (span_leaf SevenPrefixBounds.e00711 SevenCheckedRows.c00711))) (span_join (span_leaf SevenPrefixBounds.e00712 SevenCheckedRows.c00712) (span_join (span_leaf SevenPrefixBounds.e00713 SevenCheckedRows.c00713) (span_leaf SevenPrefixBounds.e00714 SevenCheckedRows.c00714)))))⟩
def g008 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,337,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00715 SevenCheckedRows.c00715) (span_leaf SevenPrefixBounds.e00716 SevenCheckedRows.c00716)) (span_join (span_leaf SevenPrefixBounds.e00717 SevenCheckedRows.c00717) (span_leaf SevenPrefixBounds.e00718 SevenCheckedRows.c00718))) (span_join (span_join (span_leaf SevenPrefixBounds.e00719 SevenCheckedRows.c00719) (span_leaf SevenPrefixBounds.e00720 SevenCheckedRows.c00720)) (span_join (span_leaf SevenPrefixBounds.e00721 SevenCheckedRows.c00721) (span_join (span_leaf SevenPrefixBounds.e00722 SevenCheckedRows.c00722) (span_leaf SevenPrefixBounds.e00723 SevenCheckedRows.c00723)))))⟩
def g009 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,347,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00724 SevenCheckedRows.c00724) (span_leaf SevenPrefixBounds.e00725 SevenCheckedRows.c00725)) (span_join (span_leaf SevenPrefixBounds.e00726 SevenCheckedRows.c00726) (span_leaf SevenPrefixBounds.e00727 SevenCheckedRows.c00727))) (span_join (span_join (span_leaf SevenPrefixBounds.e00728 SevenCheckedRows.c00728) (span_leaf SevenPrefixBounds.e00729 SevenCheckedRows.c00729)) (span_join (span_leaf SevenPrefixBounds.e00730 SevenCheckedRows.c00730) (span_leaf SevenPrefixBounds.e00731 SevenCheckedRows.c00731))))⟩
def g010 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,349,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00732 SevenCheckedRows.c00732) (span_leaf SevenPrefixBounds.e00733 SevenCheckedRows.c00733)) (span_join (span_leaf SevenPrefixBounds.e00734 SevenCheckedRows.c00734) (span_leaf SevenPrefixBounds.e00735 SevenCheckedRows.c00735))) (span_join (span_join (span_leaf SevenPrefixBounds.e00736 SevenCheckedRows.c00736) (span_leaf SevenPrefixBounds.e00737 SevenCheckedRows.c00737)) (span_join (span_leaf SevenPrefixBounds.e00738 SevenCheckedRows.c00738) (span_leaf SevenPrefixBounds.e00739 SevenCheckedRows.c00739))))⟩
def g011 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,353,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00740 SevenCheckedRows.c00740) (span_leaf SevenPrefixBounds.e00741 SevenCheckedRows.c00741)) (span_join (span_leaf SevenPrefixBounds.e00742 SevenCheckedRows.c00742) (span_leaf SevenPrefixBounds.e00743 SevenCheckedRows.c00743))) (span_join (span_join (span_leaf SevenPrefixBounds.e00744 SevenCheckedRows.c00744) (span_leaf SevenPrefixBounds.e00745 SevenCheckedRows.c00745)) (span_join (span_leaf SevenPrefixBounds.e00746 SevenCheckedRows.c00746) (span_leaf SevenPrefixBounds.e00747 SevenCheckedRows.c00747))))⟩
def g012 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,359,(span_join (span_join (span_leaf SevenPrefixBounds.e00748 SevenCheckedRows.c00748) (span_join (span_leaf SevenPrefixBounds.e00749 SevenCheckedRows.c00749) (span_leaf SevenPrefixBounds.e00750 SevenCheckedRows.c00750))) (span_join (span_join (span_leaf SevenPrefixBounds.e00751 SevenCheckedRows.c00751) (span_leaf SevenPrefixBounds.e00752 SevenCheckedRows.c00752)) (span_join (span_leaf SevenPrefixBounds.e00753 SevenCheckedRows.c00753) (span_leaf SevenPrefixBounds.e00754 SevenCheckedRows.c00754))))⟩
def g013 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,367,(span_join (span_join (span_leaf SevenPrefixBounds.e00755 SevenCheckedRows.c00755) (span_join (span_leaf SevenPrefixBounds.e00756 SevenCheckedRows.c00756) (span_leaf SevenPrefixBounds.e00757 SevenCheckedRows.c00757))) (span_join (span_join (span_leaf SevenPrefixBounds.e00758 SevenCheckedRows.c00758) (span_leaf SevenPrefixBounds.e00759 SevenCheckedRows.c00759)) (span_join (span_leaf SevenPrefixBounds.e00760 SevenCheckedRows.c00760) (span_leaf SevenPrefixBounds.e00761 SevenCheckedRows.c00761))))⟩
def g014 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,373,(span_join (span_join (span_leaf SevenPrefixBounds.e00762 SevenCheckedRows.c00762) (span_join (span_leaf SevenPrefixBounds.e00763 SevenCheckedRows.c00763) (span_leaf SevenPrefixBounds.e00764 SevenCheckedRows.c00764))) (span_join (span_join (span_leaf SevenPrefixBounds.e00765 SevenCheckedRows.c00765) (span_leaf SevenPrefixBounds.e00766 SevenCheckedRows.c00766)) (span_join (span_leaf SevenPrefixBounds.e00767 SevenCheckedRows.c00767) (span_leaf SevenPrefixBounds.e00768 SevenCheckedRows.c00768))))⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00832 : slice 5 17 479 805 1061 = SevenPrefixNumbers.s00832 := by decide +kernel
theorem e00833 : slice 5 17 479 1061 1317 = SevenPrefixNumbers.s00833 := by decide +kernel
theorem e00834 : slice 5 17 479 1317 1573 = SevenPrefixNumbers.s00834 := by decide +kernel
theorem e00835 : slice 5 17 479 1573 1647 = SevenPrefixNumbers.s00835 := by decide +kernel
theorem e00836 : slice 5 17 487 539 795 = SevenPrefixNumbers.s00836 := by decide +kernel
theorem e00837 : slice 5 17 487 795 1051 = SevenPrefixNumbers.s00837 := by decide +kernel
theorem e00838 : slice 5 17 487 1051 1307 = SevenPrefixNumbers.s00838 := by decide +kernel
theorem e00839 : slice 5 17 487 1307 1563 = SevenPrefixNumbers.s00839 := by decide +kernel
theorem e00840 : slice 5 17 487 1563 1616 = SevenPrefixNumbers.s00840 := by decide +kernel
theorem e00841 : slice 5 17 499 525 781 = SevenPrefixNumbers.s00841 := by decide +kernel
theorem e00842 : slice 5 17 499 781 1037 = SevenPrefixNumbers.s00842 := by decide +kernel
theorem e00843 : slice 5 17 499 1037 1293 = SevenPrefixNumbers.s00843 := by decide +kernel
theorem e00844 : slice 5 17 499 1293 1549 = SevenPrefixNumbers.s00844 := by decide +kernel
theorem e00845 : slice 5 17 499 1549 1574 = SevenPrefixNumbers.s00845 := by decide +kernel
theorem e00846 : slice 5 17 503 521 777 = SevenPrefixNumbers.s00846 := by decide +kernel
theorem e00847 : slice 5 17 503 777 1033 = SevenPrefixNumbers.s00847 := by decide +kernel
theorem e00848 : slice 5 17 503 1033 1289 = SevenPrefixNumbers.s00848 := by decide +kernel
theorem e00849 : slice 5 17 503 1289 1545 = SevenPrefixNumbers.s00849 := by decide +kernel
theorem e00850 : slice 5 17 503 1545 1561 = SevenPrefixNumbers.s00850 := by decide +kernel
theorem e00851 : slice 5 17 509 515 771 = SevenPrefixNumbers.s00851 := by decide +kernel
theorem e00852 : slice 5 17 509 771 1027 = SevenPrefixNumbers.s00852 := by decide +kernel
theorem e00853 : slice 5 17 509 1027 1283 = SevenPrefixNumbers.s00853 := by decide +kernel
theorem e00854 : slice 5 17 509 1283 1539 = SevenPrefixNumbers.s00854 := by decide +kernel
theorem e00855 : slice 5 17 509 1539 1543 = SevenPrefixNumbers.s00855 := by decide +kernel
theorem e00856 : slice 5 17 523 524 780 = SevenPrefixNumbers.s00856 := by decide +kernel
theorem e00857 : slice 5 17 523 780 1036 = SevenPrefixNumbers.s00857 := by decide +kernel
theorem e00858 : slice 5 17 523 1036 1292 = SevenPrefixNumbers.s00858 := by decide +kernel
theorem e00859 : slice 5 17 523 1292 1502 = SevenPrefixNumbers.s00859 := by decide +kernel
theorem e00860 : slice 5 17 547 548 804 = SevenPrefixNumbers.s00860 := by decide +kernel
theorem e00861 : slice 5 17 547 804 1060 = SevenPrefixNumbers.s00861 := by decide +kernel
theorem e00862 : slice 5 17 547 1060 1316 = SevenPrefixNumbers.s00862 := by decide +kernel
theorem e00863 : slice 5 17 547 1316 1441 = SevenPrefixNumbers.s00863 := by decide +kernel
theorem e00864 : slice 5 17 557 558 814 = SevenPrefixNumbers.s00864 := by decide +kernel
theorem e00865 : slice 5 17 557 814 1070 = SevenPrefixNumbers.s00865 := by decide +kernel
theorem e00866 : slice 5 17 557 1070 1326 = SevenPrefixNumbers.s00866 := by decide +kernel
theorem e00867 : slice 5 17 557 1326 1419 = SevenPrefixNumbers.s00867 := by decide +kernel
theorem e00868 : slice 5 17 563 564 820 = SevenPrefixNumbers.s00868 := by decide +kernel
theorem e00869 : slice 5 17 563 820 1076 = SevenPrefixNumbers.s00869 := by decide +kernel
theorem e00870 : slice 5 17 563 1076 1332 = SevenPrefixNumbers.s00870 := by decide +kernel
theorem e00871 : slice 5 17 563 1332 1406 = SevenPrefixNumbers.s00871 := by decide +kernel
theorem e00872 : slice 5 17 569 570 826 = SevenPrefixNumbers.s00872 := by decide +kernel
theorem e00873 : slice 5 17 569 826 1082 = SevenPrefixNumbers.s00873 := by decide +kernel
theorem e00874 : slice 5 17 569 1082 1338 = SevenPrefixNumbers.s00874 := by decide +kernel
theorem e00875 : slice 5 17 569 1338 1394 = SevenPrefixNumbers.s00875 := by decide +kernel
theorem e00876 : slice 5 17 577 578 834 = SevenPrefixNumbers.s00876 := by decide +kernel
theorem e00877 : slice 5 17 577 834 1090 = SevenPrefixNumbers.s00877 := by decide +kernel
theorem e00878 : slice 5 17 577 1090 1346 = SevenPrefixNumbers.s00878 := by decide +kernel
theorem e00879 : slice 5 17 577 1346 1379 = SevenPrefixNumbers.s00879 := by decide +kernel
theorem e00880 : slice 5 17 587 588 844 = SevenPrefixNumbers.s00880 := by decide +kernel
theorem e00881 : slice 5 17 587 844 1100 = SevenPrefixNumbers.s00881 := by decide +kernel
theorem e00882 : slice 5 17 587 1100 1356 = SevenPrefixNumbers.s00882 := by decide +kernel
theorem e00883 : slice 5 17 587 1356 1360 = SevenPrefixNumbers.s00883 := by decide +kernel
theorem e00884 : slice 5 17 593 594 850 = SevenPrefixNumbers.s00884 := by decide +kernel
theorem e00885 : slice 5 17 593 850 1106 = SevenPrefixNumbers.s00885 := by decide +kernel
theorem e00886 : slice 5 17 593 1106 1350 = SevenPrefixNumbers.s00886 := by decide +kernel
theorem e00887 : slice 5 17 599 600 856 = SevenPrefixNumbers.s00887 := by decide +kernel
theorem e00888 : slice 5 17 599 856 1112 = SevenPrefixNumbers.s00888 := by decide +kernel
theorem e00889 : slice 5 17 599 1112 1339 = SevenPrefixNumbers.s00889 := by decide +kernel
theorem e00890 : slice 5 17 607 608 864 = SevenPrefixNumbers.s00890 := by decide +kernel
theorem e00891 : slice 5 17 607 864 1120 = SevenPrefixNumbers.s00891 := by decide +kernel
theorem e00892 : slice 5 17 607 1120 1326 = SevenPrefixNumbers.s00892 := by decide +kernel
theorem e00893 : slice 5 17 617 618 874 = SevenPrefixNumbers.s00893 := by decide +kernel
theorem e00894 : slice 5 17 617 874 1130 = SevenPrefixNumbers.s00894 := by decide +kernel
theorem e00895 : slice 5 17 617 1130 1311 = SevenPrefixNumbers.s00895 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00832 : s00832.all (checked 5 17 479) = true := by decide +kernel
theorem c00833 : s00833.all (checked 5 17 479) = true := by decide +kernel
theorem c00834 : s00834.all (checked 5 17 479) = true := by decide +kernel
theorem c00835 : s00835.all (checked 5 17 479) = true := by decide +kernel
theorem c00836 : s00836.all (checked 5 17 487) = true := by decide +kernel
theorem c00837 : s00837.all (checked 5 17 487) = true := by decide +kernel
theorem c00838 : s00838.all (checked 5 17 487) = true := by decide +kernel
theorem c00839 : s00839.all (checked 5 17 487) = true := by decide +kernel
theorem c00840 : s00840.all (checked 5 17 487) = true := by decide +kernel
theorem c00841 : s00841.all (checked 5 17 499) = true := by decide +kernel
theorem c00842 : s00842.all (checked 5 17 499) = true := by decide +kernel
theorem c00843 : s00843.all (checked 5 17 499) = true := by decide +kernel
theorem c00844 : s00844.all (checked 5 17 499) = true := by decide +kernel
theorem c00845 : s00845.all (checked 5 17 499) = true := by decide +kernel
theorem c00846 : s00846.all (checked 5 17 503) = true := by decide +kernel
theorem c00847 : s00847.all (checked 5 17 503) = true := by decide +kernel
theorem c00848 : s00848.all (checked 5 17 503) = true := by decide +kernel
theorem c00849 : s00849.all (checked 5 17 503) = true := by decide +kernel
theorem c00850 : s00850.all (checked 5 17 503) = true := by decide +kernel
theorem c00851 : s00851.all (checked 5 17 509) = true := by decide +kernel
theorem c00852 : s00852.all (checked 5 17 509) = true := by decide +kernel
theorem c00853 : s00853.all (checked 5 17 509) = true := by decide +kernel
theorem c00854 : s00854.all (checked 5 17 509) = true := by decide +kernel
theorem c00856 : s00856.all (checked 5 17 523) = true := by decide +kernel
theorem c00857 : s00857.all (checked 5 17 523) = true := by decide +kernel
theorem c00858 : s00858.all (checked 5 17 523) = true := by decide +kernel
theorem c00859 : s00859.all (checked 5 17 523) = true := by decide +kernel
theorem c00860 : s00860.all (checked 5 17 547) = true := by decide +kernel
theorem c00861 : s00861.all (checked 5 17 547) = true := by decide +kernel
theorem c00862 : s00862.all (checked 5 17 547) = true := by decide +kernel
theorem c00863 : s00863.all (checked 5 17 547) = true := by decide +kernel
theorem c00864 : s00864.all (checked 5 17 557) = true := by decide +kernel
theorem c00865 : s00865.all (checked 5 17 557) = true := by decide +kernel
theorem c00866 : s00866.all (checked 5 17 557) = true := by decide +kernel
theorem c00867 : s00867.all (checked 5 17 557) = true := by decide +kernel
theorem c00868 : s00868.all (checked 5 17 563) = true := by decide +kernel
theorem c00869 : s00869.all (checked 5 17 563) = true := by decide +kernel
theorem c00870 : s00870.all (checked 5 17 563) = true := by decide +kernel
theorem c00871 : s00871.all (checked 5 17 563) = true := by decide +kernel
theorem c00872 : s00872.all (checked 5 17 569) = true := by decide +kernel
theorem c00873 : s00873.all (checked 5 17 569) = true := by decide +kernel
theorem c00874 : s00874.all (checked 5 17 569) = true := by decide +kernel
theorem c00875 : s00875.all (checked 5 17 569) = true := by decide +kernel
theorem c00876 : s00876.all (checked 5 17 577) = true := by decide +kernel
theorem c00877 : s00877.all (checked 5 17 577) = true := by decide +kernel
theorem c00878 : s00878.all (checked 5 17 577) = true := by decide +kernel
theorem c00879 : s00879.all (checked 5 17 577) = true := by decide +kernel
theorem c00880 : s00880.all (checked 5 17 587) = true := by decide +kernel
theorem c00881 : s00881.all (checked 5 17 587) = true := by decide +kernel
theorem c00882 : s00882.all (checked 5 17 587) = true := by decide +kernel
theorem c00884 : s00884.all (checked 5 17 593) = true := by decide +kernel
theorem c00885 : s00885.all (checked 5 17 593) = true := by decide +kernel
theorem c00886 : s00886.all (checked 5 17 593) = true := by decide +kernel
theorem c00887 : s00887.all (checked 5 17 599) = true := by decide +kernel
theorem c00888 : s00888.all (checked 5 17 599) = true := by decide +kernel
theorem c00889 : s00889.all (checked 5 17 599) = true := by decide +kernel
theorem c00890 : s00890.all (checked 5 17 607) = true := by decide +kernel
theorem c00891 : s00891.all (checked 5 17 607) = true := by decide +kernel
theorem c00892 : s00892.all (checked 5 17 607) = true := by decide +kernel
theorem c00893 : s00893.all (checked 5 17 617) = true := by decide +kernel
theorem c00894 : s00894.all (checked 5 17 617) = true := by decide +kernel
theorem c00895 : s00895.all (checked 5 17 617) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g015 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,379,(span_join (span_join (span_leaf SevenPrefixBounds.e00769 SevenCheckedRows.c00769) (span_join (span_leaf SevenPrefixBounds.e00770 SevenCheckedRows.c00770) (span_leaf SevenPrefixBounds.e00771 SevenCheckedRows.c00771))) (span_join (span_join (span_leaf SevenPrefixBounds.e00772 SevenCheckedRows.c00772) (span_leaf SevenPrefixBounds.e00773 SevenCheckedRows.c00773)) (span_join (span_leaf SevenPrefixBounds.e00774 SevenCheckedRows.c00774) (span_leaf SevenPrefixBounds.e00775 SevenCheckedRows.c00775))))⟩
def g016 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,383,(span_join (span_join (span_leaf SevenPrefixBounds.e00776 SevenCheckedRows.c00776) (span_join (span_leaf SevenPrefixBounds.e00777 SevenCheckedRows.c00777) (span_leaf SevenPrefixBounds.e00778 SevenCheckedRows.c00778))) (span_join (span_join (span_leaf SevenPrefixBounds.e00779 SevenCheckedRows.c00779) (span_leaf SevenPrefixBounds.e00780 SevenCheckedRows.c00780)) (span_join (span_leaf SevenPrefixBounds.e00781 SevenCheckedRows.c00781) (span_leaf SevenPrefixBounds.e00782 (by rfl)))))⟩
def g017 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,389,(span_join (span_join (span_leaf SevenPrefixBounds.e00783 SevenCheckedRows.c00783) (span_join (span_leaf SevenPrefixBounds.e00784 SevenCheckedRows.c00784) (span_leaf SevenPrefixBounds.e00785 SevenCheckedRows.c00785))) (span_join (span_leaf SevenPrefixBounds.e00786 SevenCheckedRows.c00786) (span_join (span_leaf SevenPrefixBounds.e00787 SevenCheckedRows.c00787) (span_leaf SevenPrefixBounds.e00788 SevenCheckedRows.c00788))))⟩
def g018 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,397,(span_join (span_join (span_leaf SevenPrefixBounds.e00789 SevenCheckedRows.c00789) (span_join (span_leaf SevenPrefixBounds.e00790 SevenCheckedRows.c00790) (span_leaf SevenPrefixBounds.e00791 SevenCheckedRows.c00791))) (span_join (span_leaf SevenPrefixBounds.e00792 SevenCheckedRows.c00792) (span_join (span_leaf SevenPrefixBounds.e00793 SevenCheckedRows.c00793) (span_leaf SevenPrefixBounds.e00794 SevenCheckedRows.c00794))))⟩
def g019 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,419,(span_join (span_join (span_leaf SevenPrefixBounds.e00795 SevenCheckedRows.c00795) (span_join (span_leaf SevenPrefixBounds.e00796 SevenCheckedRows.c00796) (span_leaf SevenPrefixBounds.e00797 SevenCheckedRows.c00797))) (span_join (span_leaf SevenPrefixBounds.e00798 SevenCheckedRows.c00798) (span_join (span_leaf SevenPrefixBounds.e00799 SevenCheckedRows.c00799) (span_leaf SevenPrefixBounds.e00800 SevenCheckedRows.c00800))))⟩
def g020 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,433,(span_join (span_join (span_leaf SevenPrefixBounds.e00801 SevenCheckedRows.c00801) (span_leaf SevenPrefixBounds.e00802 SevenCheckedRows.c00802)) (span_join (span_leaf SevenPrefixBounds.e00803 SevenCheckedRows.c00803) (span_join (span_leaf SevenPrefixBounds.e00804 SevenCheckedRows.c00804) (span_leaf SevenPrefixBounds.e00805 SevenCheckedRows.c00805))))⟩
def g021 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,439,(span_join (span_join (span_leaf SevenPrefixBounds.e00806 SevenCheckedRows.c00806) (span_leaf SevenPrefixBounds.e00807 SevenCheckedRows.c00807)) (span_join (span_leaf SevenPrefixBounds.e00808 SevenCheckedRows.c00808) (span_join (span_leaf SevenPrefixBounds.e00809 SevenCheckedRows.c00809) (span_leaf SevenPrefixBounds.e00810 SevenCheckedRows.c00810))))⟩
def g022 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,449,(span_join (span_join (span_leaf SevenPrefixBounds.e00811 SevenCheckedRows.c00811) (span_leaf SevenPrefixBounds.e00812 SevenCheckedRows.c00812)) (span_join (span_leaf SevenPrefixBounds.e00813 SevenCheckedRows.c00813) (span_join (span_leaf SevenPrefixBounds.e00814 SevenCheckedRows.c00814) (span_leaf SevenPrefixBounds.e00815 SevenCheckedRows.c00815))))⟩
def g023 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,457,(span_join (span_join (span_leaf SevenPrefixBounds.e00816 SevenCheckedRows.c00816) (span_leaf SevenPrefixBounds.e00817 SevenCheckedRows.c00817)) (span_join (span_leaf SevenPrefixBounds.e00818 SevenCheckedRows.c00818) (span_join (span_leaf SevenPrefixBounds.e00819 SevenCheckedRows.c00819) (span_leaf SevenPrefixBounds.e00820 SevenCheckedRows.c00820))))⟩
def g024 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,463,(span_join (span_join (span_leaf SevenPrefixBounds.e00821 SevenCheckedRows.c00821) (span_leaf SevenPrefixBounds.e00822 SevenCheckedRows.c00822)) (span_join (span_leaf SevenPrefixBounds.e00823 SevenCheckedRows.c00823) (span_join (span_leaf SevenPrefixBounds.e00824 SevenCheckedRows.c00824) (span_leaf SevenPrefixBounds.e00825 SevenCheckedRows.c00825))))⟩
def g025 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,467,(span_join (span_join (span_leaf SevenPrefixBounds.e00826 SevenCheckedRows.c00826) (span_leaf SevenPrefixBounds.e00827 SevenCheckedRows.c00827)) (span_join (span_leaf SevenPrefixBounds.e00828 SevenCheckedRows.c00828) (span_join (span_leaf SevenPrefixBounds.e00829 SevenCheckedRows.c00829) (span_leaf SevenPrefixBounds.e00830 SevenCheckedRows.c00830))))⟩
def g026 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,479,(span_join (span_join (span_leaf SevenPrefixBounds.e00831 SevenCheckedRows.c00831) (span_leaf SevenPrefixBounds.e00832 SevenCheckedRows.c00832)) (span_join (span_leaf SevenPrefixBounds.e00833 SevenCheckedRows.c00833) (span_join (span_leaf SevenPrefixBounds.e00834 SevenCheckedRows.c00834) (span_leaf SevenPrefixBounds.e00835 SevenCheckedRows.c00835))))⟩
def g027 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,487,(span_join (span_join (span_leaf SevenPrefixBounds.e00836 SevenCheckedRows.c00836) (span_leaf SevenPrefixBounds.e00837 SevenCheckedRows.c00837)) (span_join (span_leaf SevenPrefixBounds.e00838 SevenCheckedRows.c00838) (span_join (span_leaf SevenPrefixBounds.e00839 SevenCheckedRows.c00839) (span_leaf SevenPrefixBounds.e00840 SevenCheckedRows.c00840))))⟩
def g028 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,499,(span_join (span_join (span_leaf SevenPrefixBounds.e00841 SevenCheckedRows.c00841) (span_leaf SevenPrefixBounds.e00842 SevenCheckedRows.c00842)) (span_join (span_leaf SevenPrefixBounds.e00843 SevenCheckedRows.c00843) (span_join (span_leaf SevenPrefixBounds.e00844 SevenCheckedRows.c00844) (span_leaf SevenPrefixBounds.e00845 SevenCheckedRows.c00845))))⟩
def g029 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,503,(span_join (span_join (span_leaf SevenPrefixBounds.e00846 SevenCheckedRows.c00846) (span_leaf SevenPrefixBounds.e00847 SevenCheckedRows.c00847)) (span_join (span_leaf SevenPrefixBounds.e00848 SevenCheckedRows.c00848) (span_join (span_leaf SevenPrefixBounds.e00849 SevenCheckedRows.c00849) (span_leaf SevenPrefixBounds.e00850 SevenCheckedRows.c00850))))⟩
def g030 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,509,(span_join (span_join (span_leaf SevenPrefixBounds.e00851 SevenCheckedRows.c00851) (span_leaf SevenPrefixBounds.e00852 SevenCheckedRows.c00852)) (span_join (span_leaf SevenPrefixBounds.e00853 SevenCheckedRows.c00853) (span_join (span_leaf SevenPrefixBounds.e00854 SevenCheckedRows.c00854) (span_leaf SevenPrefixBounds.e00855 (by rfl)))))⟩
def g031 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,523,(span_join (span_join (span_leaf SevenPrefixBounds.e00856 SevenCheckedRows.c00856) (span_leaf SevenPrefixBounds.e00857 SevenCheckedRows.c00857)) (span_join (span_leaf SevenPrefixBounds.e00858 SevenCheckedRows.c00858) (span_leaf SevenPrefixBounds.e00859 SevenCheckedRows.c00859)))⟩
def g032 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,547,(span_join (span_join (span_leaf SevenPrefixBounds.e00860 SevenCheckedRows.c00860) (span_leaf SevenPrefixBounds.e00861 SevenCheckedRows.c00861)) (span_join (span_leaf SevenPrefixBounds.e00862 SevenCheckedRows.c00862) (span_leaf SevenPrefixBounds.e00863 SevenCheckedRows.c00863)))⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00896 : slice 5 17 619 620 876 = SevenPrefixNumbers.s00896 := by decide +kernel
theorem e00897 : slice 5 17 619 876 1132 = SevenPrefixNumbers.s00897 := by decide +kernel
theorem e00898 : slice 5 17 619 1132 1308 = SevenPrefixNumbers.s00898 := by decide +kernel
theorem e00899 : slice 5 17 643 644 900 = SevenPrefixNumbers.s00899 := by decide +kernel
theorem e00900 : slice 5 17 643 900 1156 = SevenPrefixNumbers.s00900 := by decide +kernel
theorem e00901 : slice 5 17 643 1156 1275 = SevenPrefixNumbers.s00901 := by decide +kernel
theorem e00902 : slice 5 17 653 654 910 = SevenPrefixNumbers.s00902 := by decide +kernel
theorem e00903 : slice 5 17 653 910 1166 = SevenPrefixNumbers.s00903 := by decide +kernel
theorem e00904 : slice 5 17 653 1166 1262 = SevenPrefixNumbers.s00904 := by decide +kernel
theorem e00905 : slice 5 17 659 660 916 = SevenPrefixNumbers.s00905 := by decide +kernel
theorem e00906 : slice 5 17 659 916 1172 = SevenPrefixNumbers.s00906 := by decide +kernel
theorem e00907 : slice 5 17 659 1172 1254 = SevenPrefixNumbers.s00907 := by decide +kernel
theorem e00908 : slice 5 17 673 674 930 = SevenPrefixNumbers.s00908 := by decide +kernel
theorem e00909 : slice 5 17 673 930 1186 = SevenPrefixNumbers.s00909 := by decide +kernel
theorem e00910 : slice 5 17 673 1186 1238 = SevenPrefixNumbers.s00910 := by decide +kernel
theorem e00911 : slice 5 17 677 678 934 = SevenPrefixNumbers.s00911 := by decide +kernel
theorem e00912 : slice 5 17 677 934 1190 = SevenPrefixNumbers.s00912 := by decide +kernel
theorem e00913 : slice 5 17 677 1190 1234 = SevenPrefixNumbers.s00913 := by decide +kernel
theorem e00914 : slice 5 17 683 684 940 = SevenPrefixNumbers.s00914 := by decide +kernel
theorem e00915 : slice 5 17 683 940 1196 = SevenPrefixNumbers.s00915 := by decide +kernel
theorem e00916 : slice 5 17 683 1196 1227 = SevenPrefixNumbers.s00916 := by decide +kernel
theorem e00917 : slice 5 17 709 710 966 = SevenPrefixNumbers.s00917 := by decide +kernel
theorem e00918 : slice 5 17 709 966 1201 = SevenPrefixNumbers.s00918 := by decide +kernel
theorem e00919 : slice 5 17 719 720 976 = SevenPrefixNumbers.s00919 := by decide +kernel
theorem e00920 : slice 5 17 719 976 1191 = SevenPrefixNumbers.s00920 := by decide +kernel
theorem e00921 : slice 5 17 727 728 984 = SevenPrefixNumbers.s00921 := by decide +kernel
theorem e00922 : slice 5 17 727 984 1184 = SevenPrefixNumbers.s00922 := by decide +kernel
theorem e00923 : slice 5 17 733 734 990 = SevenPrefixNumbers.s00923 := by decide +kernel
theorem e00924 : slice 5 17 733 990 1179 = SevenPrefixNumbers.s00924 := by decide +kernel
theorem e00925 : slice 5 17 739 740 996 = SevenPrefixNumbers.s00925 := by decide +kernel
theorem e00926 : slice 5 17 739 996 1174 = SevenPrefixNumbers.s00926 := by decide +kernel
theorem e00927 : slice 5 17 743 744 1000 = SevenPrefixNumbers.s00927 := by decide +kernel
theorem e00928 : slice 5 17 743 1000 1171 = SevenPrefixNumbers.s00928 := by decide +kernel
theorem e00929 : slice 5 17 757 758 1014 = SevenPrefixNumbers.s00929 := by decide +kernel
theorem e00930 : slice 5 17 757 1014 1159 = SevenPrefixNumbers.s00930 := by decide +kernel
theorem e00931 : slice 5 17 769 770 1026 = SevenPrefixNumbers.s00931 := by decide +kernel
theorem e00932 : slice 5 17 769 1026 1150 = SevenPrefixNumbers.s00932 := by decide +kernel
theorem e00933 : slice 5 17 773 774 1030 = SevenPrefixNumbers.s00933 := by decide +kernel
theorem e00934 : slice 5 17 773 1030 1147 = SevenPrefixNumbers.s00934 := by decide +kernel
theorem e00935 : slice 5 17 787 788 1044 = SevenPrefixNumbers.s00935 := by decide +kernel
theorem e00936 : slice 5 17 787 1044 1137 = SevenPrefixNumbers.s00936 := by decide +kernel
theorem e00937 : slice 5 17 797 798 1054 = SevenPrefixNumbers.s00937 := by decide +kernel
theorem e00938 : slice 5 17 797 1054 1130 = SevenPrefixNumbers.s00938 := by decide +kernel
theorem e00939 : slice 5 17 809 810 1066 = SevenPrefixNumbers.s00939 := by decide +kernel
theorem e00940 : slice 5 17 809 1066 1123 = SevenPrefixNumbers.s00940 := by decide +kernel
theorem e00941 : slice 5 17 823 824 1080 = SevenPrefixNumbers.s00941 := by decide +kernel
theorem e00942 : slice 5 17 823 1080 1114 = SevenPrefixNumbers.s00942 := by decide +kernel
theorem e00943 : slice 5 17 827 828 1084 = SevenPrefixNumbers.s00943 := by decide +kernel
theorem e00944 : slice 5 17 827 1084 1111 = SevenPrefixNumbers.s00944 := by decide +kernel
theorem e00945 : slice 5 17 829 830 1086 = SevenPrefixNumbers.s00945 := by decide +kernel
theorem e00946 : slice 5 17 829 1086 1110 = SevenPrefixNumbers.s00946 := by decide +kernel
theorem e00947 : slice 5 17 839 840 1096 = SevenPrefixNumbers.s00947 := by decide +kernel
theorem e00948 : slice 5 17 839 1096 1104 = SevenPrefixNumbers.s00948 := by decide +kernel
theorem e00949 : slice 5 17 853 854 1097 = SevenPrefixNumbers.s00949 := by decide +kernel
theorem e00950 : slice 5 17 857 858 1094 = SevenPrefixNumbers.s00950 := by decide +kernel
theorem e00951 : slice 5 17 859 860 1093 = SevenPrefixNumbers.s00951 := by decide +kernel
theorem e00952 : slice 5 17 863 864 1091 = SevenPrefixNumbers.s00952 := by decide +kernel
theorem e00953 : slice 5 17 877 878 1084 = SevenPrefixNumbers.s00953 := by decide +kernel
theorem e00954 : slice 5 17 883 884 1081 = SevenPrefixNumbers.s00954 := by decide +kernel
theorem e00955 : slice 5 17 887 888 1079 = SevenPrefixNumbers.s00955 := by decide +kernel
theorem e00956 : slice 5 17 907 908 1069 = SevenPrefixNumbers.s00956 := by decide +kernel
theorem e00957 : slice 5 17 929 930 1059 = SevenPrefixNumbers.s00957 := by decide +kernel
theorem e00958 : slice 5 17 937 938 1056 = SevenPrefixNumbers.s00958 := by decide +kernel
theorem e00959 : slice 5 17 947 948 1052 = SevenPrefixNumbers.s00959 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00896 : s00896.all (checked 5 17 619) = true := by decide +kernel
theorem c00897 : s00897.all (checked 5 17 619) = true := by decide +kernel
theorem c00898 : s00898.all (checked 5 17 619) = true := by decide +kernel
theorem c00899 : s00899.all (checked 5 17 643) = true := by decide +kernel
theorem c00900 : s00900.all (checked 5 17 643) = true := by decide +kernel
theorem c00901 : s00901.all (checked 5 17 643) = true := by decide +kernel
theorem c00902 : s00902.all (checked 5 17 653) = true := by decide +kernel
theorem c00903 : s00903.all (checked 5 17 653) = true := by decide +kernel
theorem c00904 : s00904.all (checked 5 17 653) = true := by decide +kernel
theorem c00905 : s00905.all (checked 5 17 659) = true := by decide +kernel
theorem c00906 : s00906.all (checked 5 17 659) = true := by decide +kernel
theorem c00907 : s00907.all (checked 5 17 659) = true := by decide +kernel
theorem c00908 : s00908.all (checked 5 17 673) = true := by decide +kernel
theorem c00909 : s00909.all (checked 5 17 673) = true := by decide +kernel
theorem c00910 : s00910.all (checked 5 17 673) = true := by decide +kernel
theorem c00911 : s00911.all (checked 5 17 677) = true := by decide +kernel
theorem c00912 : s00912.all (checked 5 17 677) = true := by decide +kernel
theorem c00913 : s00913.all (checked 5 17 677) = true := by decide +kernel
theorem c00914 : s00914.all (checked 5 17 683) = true := by decide +kernel
theorem c00915 : s00915.all (checked 5 17 683) = true := by decide +kernel
theorem c00916 : s00916.all (checked 5 17 683) = true := by decide +kernel
theorem c00917 : s00917.all (checked 5 17 709) = true := by decide +kernel
theorem c00918 : s00918.all (checked 5 17 709) = true := by decide +kernel
theorem c00919 : s00919.all (checked 5 17 719) = true := by decide +kernel
theorem c00920 : s00920.all (checked 5 17 719) = true := by decide +kernel
theorem c00921 : s00921.all (checked 5 17 727) = true := by decide +kernel
theorem c00922 : s00922.all (checked 5 17 727) = true := by decide +kernel
theorem c00923 : s00923.all (checked 5 17 733) = true := by decide +kernel
theorem c00924 : s00924.all (checked 5 17 733) = true := by decide +kernel
theorem c00925 : s00925.all (checked 5 17 739) = true := by decide +kernel
theorem c00926 : s00926.all (checked 5 17 739) = true := by decide +kernel
theorem c00927 : s00927.all (checked 5 17 743) = true := by decide +kernel
theorem c00928 : s00928.all (checked 5 17 743) = true := by decide +kernel
theorem c00929 : s00929.all (checked 5 17 757) = true := by decide +kernel
theorem c00930 : s00930.all (checked 5 17 757) = true := by decide +kernel
theorem c00931 : s00931.all (checked 5 17 769) = true := by decide +kernel
theorem c00932 : s00932.all (checked 5 17 769) = true := by decide +kernel
theorem c00933 : s00933.all (checked 5 17 773) = true := by decide +kernel
theorem c00934 : s00934.all (checked 5 17 773) = true := by decide +kernel
theorem c00935 : s00935.all (checked 5 17 787) = true := by decide +kernel
theorem c00936 : s00936.all (checked 5 17 787) = true := by decide +kernel
theorem c00937 : s00937.all (checked 5 17 797) = true := by decide +kernel
theorem c00938 : s00938.all (checked 5 17 797) = true := by decide +kernel
theorem c00939 : s00939.all (checked 5 17 809) = true := by decide +kernel
theorem c00940 : s00940.all (checked 5 17 809) = true := by decide +kernel
theorem c00941 : s00941.all (checked 5 17 823) = true := by decide +kernel
theorem c00942 : s00942.all (checked 5 17 823) = true := by decide +kernel
theorem c00943 : s00943.all (checked 5 17 827) = true := by decide +kernel
theorem c00944 : s00944.all (checked 5 17 827) = true := by decide +kernel
theorem c00945 : s00945.all (checked 5 17 829) = true := by decide +kernel
theorem c00946 : s00946.all (checked 5 17 829) = true := by decide +kernel
theorem c00947 : s00947.all (checked 5 17 839) = true := by decide +kernel
theorem c00948 : s00948.all (checked 5 17 839) = true := by decide +kernel
theorem c00949 : s00949.all (checked 5 17 853) = true := by decide +kernel
theorem c00950 : s00950.all (checked 5 17 857) = true := by decide +kernel
theorem c00951 : s00951.all (checked 5 17 859) = true := by decide +kernel
theorem c00952 : s00952.all (checked 5 17 863) = true := by decide +kernel
theorem c00953 : s00953.all (checked 5 17 877) = true := by decide +kernel
theorem c00954 : s00954.all (checked 5 17 883) = true := by decide +kernel
theorem c00955 : s00955.all (checked 5 17 887) = true := by decide +kernel
theorem c00956 : s00956.all (checked 5 17 907) = true := by decide +kernel
theorem c00957 : s00957.all (checked 5 17 929) = true := by decide +kernel
theorem c00958 : s00958.all (checked 5 17 937) = true := by decide +kernel
theorem c00959 : s00959.all (checked 5 17 947) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g033 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,557,(span_join (span_join (span_leaf SevenPrefixBounds.e00864 SevenCheckedRows.c00864) (span_leaf SevenPrefixBounds.e00865 SevenCheckedRows.c00865)) (span_join (span_leaf SevenPrefixBounds.e00866 SevenCheckedRows.c00866) (span_leaf SevenPrefixBounds.e00867 SevenCheckedRows.c00867)))⟩
def g034 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,563,(span_join (span_join (span_leaf SevenPrefixBounds.e00868 SevenCheckedRows.c00868) (span_leaf SevenPrefixBounds.e00869 SevenCheckedRows.c00869)) (span_join (span_leaf SevenPrefixBounds.e00870 SevenCheckedRows.c00870) (span_leaf SevenPrefixBounds.e00871 SevenCheckedRows.c00871)))⟩
def g035 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,569,(span_join (span_join (span_leaf SevenPrefixBounds.e00872 SevenCheckedRows.c00872) (span_leaf SevenPrefixBounds.e00873 SevenCheckedRows.c00873)) (span_join (span_leaf SevenPrefixBounds.e00874 SevenCheckedRows.c00874) (span_leaf SevenPrefixBounds.e00875 SevenCheckedRows.c00875)))⟩
def g036 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,577,(span_join (span_join (span_leaf SevenPrefixBounds.e00876 SevenCheckedRows.c00876) (span_leaf SevenPrefixBounds.e00877 SevenCheckedRows.c00877)) (span_join (span_leaf SevenPrefixBounds.e00878 SevenCheckedRows.c00878) (span_leaf SevenPrefixBounds.e00879 SevenCheckedRows.c00879)))⟩
def g037 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,587,(span_join (span_join (span_leaf SevenPrefixBounds.e00880 SevenCheckedRows.c00880) (span_leaf SevenPrefixBounds.e00881 SevenCheckedRows.c00881)) (span_join (span_leaf SevenPrefixBounds.e00882 SevenCheckedRows.c00882) (span_leaf SevenPrefixBounds.e00883 (by rfl))))⟩
def g038 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,593,(span_join (span_leaf SevenPrefixBounds.e00884 SevenCheckedRows.c00884) (span_join (span_leaf SevenPrefixBounds.e00885 SevenCheckedRows.c00885) (span_leaf SevenPrefixBounds.e00886 SevenCheckedRows.c00886)))⟩
def g039 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,599,(span_join (span_leaf SevenPrefixBounds.e00887 SevenCheckedRows.c00887) (span_join (span_leaf SevenPrefixBounds.e00888 SevenCheckedRows.c00888) (span_leaf SevenPrefixBounds.e00889 SevenCheckedRows.c00889)))⟩
def g040 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,607,(span_join (span_leaf SevenPrefixBounds.e00890 SevenCheckedRows.c00890) (span_join (span_leaf SevenPrefixBounds.e00891 SevenCheckedRows.c00891) (span_leaf SevenPrefixBounds.e00892 SevenCheckedRows.c00892)))⟩
def g041 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,617,(span_join (span_leaf SevenPrefixBounds.e00893 SevenCheckedRows.c00893) (span_join (span_leaf SevenPrefixBounds.e00894 SevenCheckedRows.c00894) (span_leaf SevenPrefixBounds.e00895 SevenCheckedRows.c00895)))⟩
def g042 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,619,(span_join (span_leaf SevenPrefixBounds.e00896 SevenCheckedRows.c00896) (span_join (span_leaf SevenPrefixBounds.e00897 SevenCheckedRows.c00897) (span_leaf SevenPrefixBounds.e00898 SevenCheckedRows.c00898)))⟩
def g043 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,643,(span_join (span_leaf SevenPrefixBounds.e00899 SevenCheckedRows.c00899) (span_join (span_leaf SevenPrefixBounds.e00900 SevenCheckedRows.c00900) (span_leaf SevenPrefixBounds.e00901 SevenCheckedRows.c00901)))⟩
def g044 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,653,(span_join (span_leaf SevenPrefixBounds.e00902 SevenCheckedRows.c00902) (span_join (span_leaf SevenPrefixBounds.e00903 SevenCheckedRows.c00903) (span_leaf SevenPrefixBounds.e00904 SevenCheckedRows.c00904)))⟩
def g045 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,659,(span_join (span_leaf SevenPrefixBounds.e00905 SevenCheckedRows.c00905) (span_join (span_leaf SevenPrefixBounds.e00906 SevenCheckedRows.c00906) (span_leaf SevenPrefixBounds.e00907 SevenCheckedRows.c00907)))⟩
def g046 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,673,(span_join (span_leaf SevenPrefixBounds.e00908 SevenCheckedRows.c00908) (span_join (span_leaf SevenPrefixBounds.e00909 SevenCheckedRows.c00909) (span_leaf SevenPrefixBounds.e00910 SevenCheckedRows.c00910)))⟩
def g047 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,677,(span_join (span_leaf SevenPrefixBounds.e00911 SevenCheckedRows.c00911) (span_join (span_leaf SevenPrefixBounds.e00912 SevenCheckedRows.c00912) (span_leaf SevenPrefixBounds.e00913 SevenCheckedRows.c00913)))⟩
def g048 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,683,(span_join (span_leaf SevenPrefixBounds.e00914 SevenCheckedRows.c00914) (span_join (span_leaf SevenPrefixBounds.e00915 SevenCheckedRows.c00915) (span_leaf SevenPrefixBounds.e00916 SevenCheckedRows.c00916)))⟩
def g049 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,709,(span_join (span_leaf SevenPrefixBounds.e00917 SevenCheckedRows.c00917) (span_leaf SevenPrefixBounds.e00918 SevenCheckedRows.c00918))⟩
def g050 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,719,(span_join (span_leaf SevenPrefixBounds.e00919 SevenCheckedRows.c00919) (span_leaf SevenPrefixBounds.e00920 SevenCheckedRows.c00920))⟩
def g051 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,727,(span_join (span_leaf SevenPrefixBounds.e00921 SevenCheckedRows.c00921) (span_leaf SevenPrefixBounds.e00922 SevenCheckedRows.c00922))⟩
def g052 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,733,(span_join (span_leaf SevenPrefixBounds.e00923 SevenCheckedRows.c00923) (span_leaf SevenPrefixBounds.e00924 SevenCheckedRows.c00924))⟩
def g053 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,739,(span_join (span_leaf SevenPrefixBounds.e00925 SevenCheckedRows.c00925) (span_leaf SevenPrefixBounds.e00926 SevenCheckedRows.c00926))⟩
def g054 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,743,(span_join (span_leaf SevenPrefixBounds.e00927 SevenCheckedRows.c00927) (span_leaf SevenPrefixBounds.e00928 SevenCheckedRows.c00928))⟩
def g055 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,757,(span_join (span_leaf SevenPrefixBounds.e00929 SevenCheckedRows.c00929) (span_leaf SevenPrefixBounds.e00930 SevenCheckedRows.c00930))⟩
def g056 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,769,(span_join (span_leaf SevenPrefixBounds.e00931 SevenCheckedRows.c00931) (span_leaf SevenPrefixBounds.e00932 SevenCheckedRows.c00932))⟩
def g057 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,773,(span_join (span_leaf SevenPrefixBounds.e00933 SevenCheckedRows.c00933) (span_leaf SevenPrefixBounds.e00934 SevenCheckedRows.c00934))⟩
def g058 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,787,(span_join (span_leaf SevenPrefixBounds.e00935 SevenCheckedRows.c00935) (span_leaf SevenPrefixBounds.e00936 SevenCheckedRows.c00936))⟩
def g059 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,797,(span_join (span_leaf SevenPrefixBounds.e00937 SevenCheckedRows.c00937) (span_leaf SevenPrefixBounds.e00938 SevenCheckedRows.c00938))⟩
def g060 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,809,(span_join (span_leaf SevenPrefixBounds.e00939 SevenCheckedRows.c00939) (span_leaf SevenPrefixBounds.e00940 SevenCheckedRows.c00940))⟩
def g061 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,823,(span_join (span_leaf SevenPrefixBounds.e00941 SevenCheckedRows.c00941) (span_leaf SevenPrefixBounds.e00942 SevenCheckedRows.c00942))⟩
def g062 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,827,(span_join (span_leaf SevenPrefixBounds.e00943 SevenCheckedRows.c00943) (span_leaf SevenPrefixBounds.e00944 SevenCheckedRows.c00944))⟩
def g063 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,829,(span_join (span_leaf SevenPrefixBounds.e00945 SevenCheckedRows.c00945) (span_leaf SevenPrefixBounds.e00946 SevenCheckedRows.c00946))⟩
def g064 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,839,(span_join (span_leaf SevenPrefixBounds.e00947 SevenCheckedRows.c00947) (span_leaf SevenPrefixBounds.e00948 SevenCheckedRows.c00948))⟩
def g065 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,853,(span_leaf SevenPrefixBounds.e00949 SevenCheckedRows.c00949)⟩
def g066 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,857,(span_leaf SevenPrefixBounds.e00950 SevenCheckedRows.c00950)⟩
def g067 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,859,(span_leaf SevenPrefixBounds.e00951 SevenCheckedRows.c00951)⟩
def g068 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,863,(span_leaf SevenPrefixBounds.e00952 SevenCheckedRows.c00952)⟩
def g069 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,877,(span_leaf SevenPrefixBounds.e00953 SevenCheckedRows.c00953)⟩
def g070 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,883,(span_leaf SevenPrefixBounds.e00954 SevenCheckedRows.c00954)⟩
def g071 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,887,(span_leaf SevenPrefixBounds.e00955 SevenCheckedRows.c00955)⟩
def g072 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,907,(span_leaf SevenPrefixBounds.e00956 SevenCheckedRows.c00956)⟩
def g073 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,929,(span_leaf SevenPrefixBounds.e00957 SevenCheckedRows.c00957)⟩
def g074 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,937,(span_leaf SevenPrefixBounds.e00958 SevenCheckedRows.c00958)⟩
def g075 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,947,(span_leaf SevenPrefixBounds.e00959 SevenCheckedRows.c00959)⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e00960 : slice 5 17 967 968 1044 = SevenPrefixNumbers.s00960 := by decide +kernel
theorem e00961 : slice 5 17 977 978 1040 = SevenPrefixNumbers.s00961 := by decide +kernel
theorem e00962 : slice 5 17 983 984 1038 = SevenPrefixNumbers.s00962 := by decide +kernel
theorem e00963 : slice 5 17 997 998 1033 = SevenPrefixNumbers.s00963 := by decide +kernel
theorem e00964 : slice 5 17 1009 1010 1029 = SevenPrefixNumbers.s00964 := by decide +kernel
theorem e00965 : slice 5 17 1013 1014 1027 = SevenPrefixNumbers.s00965 := by decide +kernel
theorem e00966 : slice 5 17 1019 1020 1025 = SevenPrefixNumbers.s00966 := by decide +kernel
theorem e00967 : slice 5 19 97 9217 9473 = SevenPrefixNumbers.s00967 := by decide +kernel
theorem e00968 : slice 5 19 97 9473 9729 = SevenPrefixNumbers.s00968 := by decide +kernel
theorem e00969 : slice 5 19 97 9729 9985 = SevenPrefixNumbers.s00969 := by decide +kernel
theorem e00970 : slice 5 19 97 9985 10241 = SevenPrefixNumbers.s00970 := by decide +kernel
theorem e00971 : slice 5 19 97 10241 10497 = SevenPrefixNumbers.s00971 := by decide +kernel
theorem e00972 : slice 5 19 97 10497 10753 = SevenPrefixNumbers.s00972 := by decide +kernel
theorem e00973 : slice 5 19 97 10753 11009 = SevenPrefixNumbers.s00973 := by decide +kernel
theorem e00974 : slice 5 19 97 11009 11265 = SevenPrefixNumbers.s00974 := by decide +kernel
theorem e00975 : slice 5 19 97 11265 11521 = SevenPrefixNumbers.s00975 := by decide +kernel
theorem e00976 : slice 5 19 97 11521 11777 = SevenPrefixNumbers.s00976 := by decide +kernel
theorem e00977 : slice 5 19 97 11777 12033 = SevenPrefixNumbers.s00977 := by decide +kernel
theorem e00978 : slice 5 19 97 12033 12289 = SevenPrefixNumbers.s00978 := by decide +kernel
theorem e00979 : slice 5 19 97 12289 12545 = SevenPrefixNumbers.s00979 := by decide +kernel
theorem e00980 : slice 5 19 97 12545 12801 = SevenPrefixNumbers.s00980 := by decide +kernel
theorem e00981 : slice 5 19 97 12801 13057 = SevenPrefixNumbers.s00981 := by decide +kernel
theorem e00982 : slice 5 19 97 13057 13313 = SevenPrefixNumbers.s00982 := by decide +kernel
theorem e00983 : slice 5 19 97 13313 13569 = SevenPrefixNumbers.s00983 := by decide +kernel
theorem e00984 : slice 5 19 97 13569 13825 = SevenPrefixNumbers.s00984 := by decide +kernel
theorem e00985 : slice 5 19 97 13825 14081 = SevenPrefixNumbers.s00985 := by decide +kernel
theorem e00986 : slice 5 19 97 14081 14337 = SevenPrefixNumbers.s00986 := by decide +kernel
theorem e00987 : slice 5 19 97 14337 14593 = SevenPrefixNumbers.s00987 := by decide +kernel
theorem e00988 : slice 5 19 97 14593 14849 = SevenPrefixNumbers.s00988 := by decide +kernel
theorem e00989 : slice 5 19 97 14849 15105 = SevenPrefixNumbers.s00989 := by decide +kernel
theorem e00990 : slice 5 19 97 15105 15361 = SevenPrefixNumbers.s00990 := by decide +kernel
theorem e00991 : slice 5 19 97 15361 15617 = SevenPrefixNumbers.s00991 := by decide +kernel
theorem e00992 : slice 5 19 97 15617 15873 = SevenPrefixNumbers.s00992 := by decide +kernel
theorem e00993 : slice 5 19 97 15873 16129 = SevenPrefixNumbers.s00993 := by decide +kernel
theorem e00994 : slice 5 19 97 16129 16385 = SevenPrefixNumbers.s00994 := by decide +kernel
theorem e00995 : slice 5 19 97 16385 16641 = SevenPrefixNumbers.s00995 := by decide +kernel
theorem e00996 : slice 5 19 97 16641 16897 = SevenPrefixNumbers.s00996 := by decide +kernel
theorem e00997 : slice 5 19 97 16897 17153 = SevenPrefixNumbers.s00997 := by decide +kernel
theorem e00998 : slice 5 19 97 17153 17409 = SevenPrefixNumbers.s00998 := by decide +kernel
theorem e00999 : slice 5 19 97 17409 17665 = SevenPrefixNumbers.s00999 := by decide +kernel
theorem e01000 : slice 5 19 97 17665 17921 = SevenPrefixNumbers.s01000 := by decide +kernel
theorem e01001 : slice 5 19 97 17921 18177 = SevenPrefixNumbers.s01001 := by decide +kernel
theorem e01002 : slice 5 19 97 18177 18433 = SevenPrefixNumbers.s01002 := by decide +kernel
theorem e01003 : slice 5 19 97 18433 18689 = SevenPrefixNumbers.s01003 := by decide +kernel
theorem e01004 : slice 5 19 97 18689 18945 = SevenPrefixNumbers.s01004 := by decide +kernel
theorem e01005 : slice 5 19 97 18945 19201 = SevenPrefixNumbers.s01005 := by decide +kernel
theorem e01006 : slice 5 19 97 19201 19457 = SevenPrefixNumbers.s01006 := by decide +kernel
theorem e01007 : slice 5 19 97 19457 19713 = SevenPrefixNumbers.s01007 := by decide +kernel
theorem e01008 : slice 5 19 97 19713 19969 = SevenPrefixNumbers.s01008 := by decide +kernel
theorem e01009 : slice 5 19 97 19969 20225 = SevenPrefixNumbers.s01009 := by decide +kernel
theorem e01010 : slice 5 19 97 20225 20481 = SevenPrefixNumbers.s01010 := by decide +kernel
theorem e01011 : slice 5 19 97 20481 20737 = SevenPrefixNumbers.s01011 := by decide +kernel
theorem e01012 : slice 5 19 97 20737 20993 = SevenPrefixNumbers.s01012 := by decide +kernel
theorem e01013 : slice 5 19 97 20993 21249 = SevenPrefixNumbers.s01013 := by decide +kernel
theorem e01014 : slice 5 19 97 21249 21505 = SevenPrefixNumbers.s01014 := by decide +kernel
theorem e01015 : slice 5 19 97 21505 21761 = SevenPrefixNumbers.s01015 := by decide +kernel
theorem e01016 : slice 5 19 97 21761 22017 = SevenPrefixNumbers.s01016 := by decide +kernel
theorem e01017 : slice 5 19 97 22017 22273 = SevenPrefixNumbers.s01017 := by decide +kernel
theorem e01018 : slice 5 19 97 22273 22529 = SevenPrefixNumbers.s01018 := by decide +kernel
theorem e01019 : slice 5 19 97 22529 22785 = SevenPrefixNumbers.s01019 := by decide +kernel
theorem e01020 : slice 5 19 97 22785 23041 = SevenPrefixNumbers.s01020 := by decide +kernel
theorem e01021 : slice 5 19 97 23041 23297 = SevenPrefixNumbers.s01021 := by decide +kernel
theorem e01022 : slice 5 19 97 23297 23553 = SevenPrefixNumbers.s01022 := by decide +kernel
theorem e01023 : slice 5 19 97 23553 23809 = SevenPrefixNumbers.s01023 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e01024 : slice 5 19 97 23809 24065 = SevenPrefixNumbers.s01024 := by decide +kernel
theorem e01025 : slice 5 19 97 24065 24321 = SevenPrefixNumbers.s01025 := by decide +kernel
theorem e01026 : slice 5 19 97 24321 24577 = SevenPrefixNumbers.s01026 := by decide +kernel
theorem e01027 : slice 5 19 97 24577 24833 = SevenPrefixNumbers.s01027 := by decide +kernel
theorem e01028 : slice 5 19 97 24833 25089 = SevenPrefixNumbers.s01028 := by decide +kernel
theorem e01029 : slice 5 19 97 25089 25345 = SevenPrefixNumbers.s01029 := by decide +kernel
theorem e01030 : slice 5 19 97 25345 25601 = SevenPrefixNumbers.s01030 := by decide +kernel
theorem e01031 : slice 5 19 97 25601 25857 = SevenPrefixNumbers.s01031 := by decide +kernel
theorem e01032 : slice 5 19 97 25857 26113 = SevenPrefixNumbers.s01032 := by decide +kernel
theorem e01033 : slice 5 19 97 26113 26369 = SevenPrefixNumbers.s01033 := by decide +kernel
theorem e01034 : slice 5 19 97 26369 26625 = SevenPrefixNumbers.s01034 := by decide +kernel
theorem e01035 : slice 5 19 97 26625 26881 = SevenPrefixNumbers.s01035 := by decide +kernel
theorem e01036 : slice 5 19 97 26881 27137 = SevenPrefixNumbers.s01036 := by decide +kernel
theorem e01037 : slice 5 19 97 27137 27393 = SevenPrefixNumbers.s01037 := by decide +kernel
theorem e01038 : slice 5 19 97 27393 27649 = SevenPrefixNumbers.s01038 := by decide +kernel
theorem e01039 : slice 5 19 103 1399 1655 = SevenPrefixNumbers.s01039 := by decide +kernel
theorem e01040 : slice 5 19 103 1655 1911 = SevenPrefixNumbers.s01040 := by decide +kernel
theorem e01041 : slice 5 19 103 1911 2167 = SevenPrefixNumbers.s01041 := by decide +kernel
theorem e01042 : slice 5 19 103 2167 2423 = SevenPrefixNumbers.s01042 := by decide +kernel
theorem e01043 : slice 5 19 103 2423 2679 = SevenPrefixNumbers.s01043 := by decide +kernel
theorem e01044 : slice 5 19 103 2679 2935 = SevenPrefixNumbers.s01044 := by decide +kernel
theorem e01045 : slice 5 19 103 2935 3191 = SevenPrefixNumbers.s01045 := by decide +kernel
theorem e01046 : slice 5 19 103 3191 3447 = SevenPrefixNumbers.s01046 := by decide +kernel
theorem e01047 : slice 5 19 103 3447 3703 = SevenPrefixNumbers.s01047 := by decide +kernel
theorem e01048 : slice 5 19 103 3703 3959 = SevenPrefixNumbers.s01048 := by decide +kernel
theorem e01049 : slice 5 19 103 3959 4197 = SevenPrefixNumbers.s01049 := by decide +kernel
theorem e01050 : slice 5 19 107 926 1182 = SevenPrefixNumbers.s01050 := by decide +kernel
theorem e01051 : slice 5 19 107 1182 1438 = SevenPrefixNumbers.s01051 := by decide +kernel
theorem e01052 : slice 5 19 107 1438 1694 = SevenPrefixNumbers.s01052 := by decide +kernel
theorem e01053 : slice 5 19 107 1694 1950 = SevenPrefixNumbers.s01053 := by decide +kernel
theorem e01054 : slice 5 19 107 1950 2206 = SevenPrefixNumbers.s01054 := by decide +kernel
theorem e01055 : slice 5 19 107 2206 2462 = SevenPrefixNumbers.s01055 := by decide +kernel
theorem e01056 : slice 5 19 107 2462 2718 = SevenPrefixNumbers.s01056 := by decide +kernel
theorem e01057 : slice 5 19 107 2718 2776 = SevenPrefixNumbers.s01057 := by decide +kernel
theorem e01058 : slice 5 19 109 798 1054 = SevenPrefixNumbers.s01058 := by decide +kernel
theorem e01059 : slice 5 19 109 1054 1310 = SevenPrefixNumbers.s01059 := by decide +kernel
theorem e01060 : slice 5 19 109 1310 1566 = SevenPrefixNumbers.s01060 := by decide +kernel
theorem e01061 : slice 5 19 109 1566 1822 = SevenPrefixNumbers.s01061 := by decide +kernel
theorem e01062 : slice 5 19 109 1822 2078 = SevenPrefixNumbers.s01062 := by decide +kernel
theorem e01063 : slice 5 19 109 2078 2334 = SevenPrefixNumbers.s01063 := by decide +kernel
theorem e01064 : slice 5 19 109 2334 2393 = SevenPrefixNumbers.s01064 := by decide +kernel
theorem e01065 : slice 5 19 113 633 889 = SevenPrefixNumbers.s01065 := by decide +kernel
theorem e01066 : slice 5 19 113 889 1145 = SevenPrefixNumbers.s01066 := by decide +kernel
theorem e01067 : slice 5 19 113 1145 1401 = SevenPrefixNumbers.s01067 := by decide +kernel
theorem e01068 : slice 5 19 113 1401 1657 = SevenPrefixNumbers.s01068 := by decide +kernel
theorem e01069 : slice 5 19 113 1657 1898 = SevenPrefixNumbers.s01069 := by decide +kernel
theorem e01070 : slice 5 19 127 391 647 = SevenPrefixNumbers.s01070 := by decide +kernel
theorem e01071 : slice 5 19 127 647 903 = SevenPrefixNumbers.s01071 := by decide +kernel
theorem e01072 : slice 5 19 127 903 1159 = SevenPrefixNumbers.s01072 := by decide +kernel
theorem e01073 : slice 5 19 127 1159 1171 = SevenPrefixNumbers.s01073 := by decide +kernel
theorem e01074 : slice 5 19 137 319 575 = SevenPrefixNumbers.s01074 := by decide +kernel
theorem e01075 : slice 5 19 137 575 831 = SevenPrefixNumbers.s01075 := by decide +kernel
theorem e01076 : slice 5 19 137 831 956 = SevenPrefixNumbers.s01076 := by decide +kernel
theorem e01077 : slice 5 19 139 309 565 = SevenPrefixNumbers.s01077 := by decide +kernel
theorem e01078 : slice 5 19 139 565 821 = SevenPrefixNumbers.s01078 := by decide +kernel
theorem e01079 : slice 5 19 139 821 925 = SevenPrefixNumbers.s01079 := by decide +kernel
theorem e01080 : slice 5 19 149 269 525 = SevenPrefixNumbers.s01080 := by decide +kernel
theorem e01081 : slice 5 19 149 525 781 = SevenPrefixNumbers.s01081 := by decide +kernel
theorem e01082 : slice 5 19 149 781 805 = SevenPrefixNumbers.s01082 := by decide +kernel
theorem e01083 : slice 5 19 157 246 502 = SevenPrefixNumbers.s01083 := by decide +kernel
theorem e01084 : slice 5 19 157 502 737 = SevenPrefixNumbers.s01084 := by decide +kernel
theorem e01085 : slice 5 19 163 233 489 = SevenPrefixNumbers.s01085 := by decide +kernel
theorem e01086 : slice 5 19 163 489 697 = SevenPrefixNumbers.s01086 := by decide +kernel
theorem e01087 : slice 5 19 167 225 481 = SevenPrefixNumbers.s01087 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c00960 : s00960.all (checked 5 17 967) = true := by decide +kernel
theorem c00961 : s00961.all (checked 5 17 977) = true := by decide +kernel
theorem c00962 : s00962.all (checked 5 17 983) = true := by decide +kernel
theorem c00963 : s00963.all (checked 5 17 997) = true := by decide +kernel
theorem c00964 : s00964.all (checked 5 17 1009) = true := by decide +kernel
theorem c00965 : s00965.all (checked 5 17 1013) = true := by decide +kernel
theorem c00967 : s00967.all (checked 5 19 97) = true := by decide +kernel
theorem c00968 : s00968.all (checked 5 19 97) = true := by decide +kernel
theorem c00969 : s00969.all (checked 5 19 97) = true := by decide +kernel
theorem c00970 : s00970.all (checked 5 19 97) = true := by decide +kernel
theorem c00971 : s00971.all (checked 5 19 97) = true := by decide +kernel
theorem c00972 : s00972.all (checked 5 19 97) = true := by decide +kernel
theorem c00973 : s00973.all (checked 5 19 97) = true := by decide +kernel
theorem c00974 : s00974.all (checked 5 19 97) = true := by decide +kernel
theorem c00975 : s00975.all (checked 5 19 97) = true := by decide +kernel
theorem c00976 : s00976.all (checked 5 19 97) = true := by decide +kernel
theorem c00977 : s00977.all (checked 5 19 97) = true := by decide +kernel
theorem c00978 : s00978.all (checked 5 19 97) = true := by decide +kernel
theorem c00979 : s00979.all (checked 5 19 97) = true := by decide +kernel
theorem c00980 : s00980.all (checked 5 19 97) = true := by decide +kernel
theorem c00981 : s00981.all (checked 5 19 97) = true := by decide +kernel
theorem c00982 : s00982.all (checked 5 19 97) = true := by decide +kernel
theorem c00983 : s00983.all (checked 5 19 97) = true := by decide +kernel
theorem c00984 : s00984.all (checked 5 19 97) = true := by decide +kernel
theorem c00985 : s00985.all (checked 5 19 97) = true := by decide +kernel
theorem c00986 : s00986.all (checked 5 19 97) = true := by decide +kernel
theorem c00987 : s00987.all (checked 5 19 97) = true := by decide +kernel
theorem c00988 : s00988.all (checked 5 19 97) = true := by decide +kernel
theorem c00989 : s00989.all (checked 5 19 97) = true := by decide +kernel
theorem c00990 : s00990.all (checked 5 19 97) = true := by decide +kernel
theorem c00991 : s00991.all (checked 5 19 97) = true := by decide +kernel
theorem c00992 : s00992.all (checked 5 19 97) = true := by decide +kernel
theorem c00993 : s00993.all (checked 5 19 97) = true := by decide +kernel
theorem c00994 : s00994.all (checked 5 19 97) = true := by decide +kernel
theorem c00995 : s00995.all (checked 5 19 97) = true := by decide +kernel
theorem c00996 : s00996.all (checked 5 19 97) = true := by decide +kernel
theorem c00997 : s00997.all (checked 5 19 97) = true := by decide +kernel
theorem c00998 : s00998.all (checked 5 19 97) = true := by decide +kernel
theorem c00999 : s00999.all (checked 5 19 97) = true := by decide +kernel
theorem c01000 : s01000.all (checked 5 19 97) = true := by decide +kernel
theorem c01001 : s01001.all (checked 5 19 97) = true := by decide +kernel
theorem c01002 : s01002.all (checked 5 19 97) = true := by decide +kernel
theorem c01003 : s01003.all (checked 5 19 97) = true := by decide +kernel
theorem c01004 : s01004.all (checked 5 19 97) = true := by decide +kernel
theorem c01005 : s01005.all (checked 5 19 97) = true := by decide +kernel
theorem c01006 : s01006.all (checked 5 19 97) = true := by decide +kernel
theorem c01007 : s01007.all (checked 5 19 97) = true := by decide +kernel
theorem c01008 : s01008.all (checked 5 19 97) = true := by decide +kernel
theorem c01009 : s01009.all (checked 5 19 97) = true := by decide +kernel
theorem c01010 : s01010.all (checked 5 19 97) = true := by decide +kernel
theorem c01011 : s01011.all (checked 5 19 97) = true := by decide +kernel
theorem c01012 : s01012.all (checked 5 19 97) = true := by decide +kernel
theorem c01013 : s01013.all (checked 5 19 97) = true := by decide +kernel
theorem c01014 : s01014.all (checked 5 19 97) = true := by decide +kernel
theorem c01015 : s01015.all (checked 5 19 97) = true := by decide +kernel
theorem c01016 : s01016.all (checked 5 19 97) = true := by decide +kernel
theorem c01017 : s01017.all (checked 5 19 97) = true := by decide +kernel
theorem c01018 : s01018.all (checked 5 19 97) = true := by decide +kernel
theorem c01019 : s01019.all (checked 5 19 97) = true := by decide +kernel
theorem c01020 : s01020.all (checked 5 19 97) = true := by decide +kernel
theorem c01021 : s01021.all (checked 5 19 97) = true := by decide +kernel
theorem c01022 : s01022.all (checked 5 19 97) = true := by decide +kernel
theorem c01023 : s01023.all (checked 5 19 97) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c01024 : s01024.all (checked 5 19 97) = true := by decide +kernel
theorem c01025 : s01025.all (checked 5 19 97) = true := by decide +kernel
theorem c01026 : s01026.all (checked 5 19 97) = true := by decide +kernel
theorem c01027 : s01027.all (checked 5 19 97) = true := by decide +kernel
theorem c01028 : s01028.all (checked 5 19 97) = true := by decide +kernel
theorem c01029 : s01029.all (checked 5 19 97) = true := by decide +kernel
theorem c01030 : s01030.all (checked 5 19 97) = true := by decide +kernel
theorem c01031 : s01031.all (checked 5 19 97) = true := by decide +kernel
theorem c01032 : s01032.all (checked 5 19 97) = true := by decide +kernel
theorem c01033 : s01033.all (checked 5 19 97) = true := by decide +kernel
theorem c01034 : s01034.all (checked 5 19 97) = true := by decide +kernel
theorem c01035 : s01035.all (checked 5 19 97) = true := by decide +kernel
theorem c01036 : s01036.all (checked 5 19 97) = true := by decide +kernel
theorem c01037 : s01037.all (checked 5 19 97) = true := by decide +kernel
theorem c01038 : s01038.all (checked 5 19 97) = true := by decide +kernel
theorem c01039 : s01039.all (checked 5 19 103) = true := by decide +kernel
theorem c01040 : s01040.all (checked 5 19 103) = true := by decide +kernel
theorem c01041 : s01041.all (checked 5 19 103) = true := by decide +kernel
theorem c01042 : s01042.all (checked 5 19 103) = true := by decide +kernel
theorem c01043 : s01043.all (checked 5 19 103) = true := by decide +kernel
theorem c01044 : s01044.all (checked 5 19 103) = true := by decide +kernel
theorem c01045 : s01045.all (checked 5 19 103) = true := by decide +kernel
theorem c01046 : s01046.all (checked 5 19 103) = true := by decide +kernel
theorem c01047 : s01047.all (checked 5 19 103) = true := by decide +kernel
theorem c01048 : s01048.all (checked 5 19 103) = true := by decide +kernel
theorem c01049 : s01049.all (checked 5 19 103) = true := by decide +kernel
theorem c01050 : s01050.all (checked 5 19 107) = true := by decide +kernel
theorem c01051 : s01051.all (checked 5 19 107) = true := by decide +kernel
theorem c01052 : s01052.all (checked 5 19 107) = true := by decide +kernel
theorem c01053 : s01053.all (checked 5 19 107) = true := by decide +kernel
theorem c01054 : s01054.all (checked 5 19 107) = true := by decide +kernel
theorem c01055 : s01055.all (checked 5 19 107) = true := by decide +kernel
theorem c01056 : s01056.all (checked 5 19 107) = true := by decide +kernel
theorem c01057 : s01057.all (checked 5 19 107) = true := by decide +kernel
theorem c01058 : s01058.all (checked 5 19 109) = true := by decide +kernel
theorem c01059 : s01059.all (checked 5 19 109) = true := by decide +kernel
theorem c01060 : s01060.all (checked 5 19 109) = true := by decide +kernel
theorem c01061 : s01061.all (checked 5 19 109) = true := by decide +kernel
theorem c01062 : s01062.all (checked 5 19 109) = true := by decide +kernel
theorem c01063 : s01063.all (checked 5 19 109) = true := by decide +kernel
theorem c01064 : s01064.all (checked 5 19 109) = true := by decide +kernel
theorem c01065 : s01065.all (checked 5 19 113) = true := by decide +kernel
theorem c01066 : s01066.all (checked 5 19 113) = true := by decide +kernel
theorem c01067 : s01067.all (checked 5 19 113) = true := by decide +kernel
theorem c01068 : s01068.all (checked 5 19 113) = true := by decide +kernel
theorem c01069 : s01069.all (checked 5 19 113) = true := by decide +kernel
theorem c01070 : s01070.all (checked 5 19 127) = true := by decide +kernel
theorem c01071 : s01071.all (checked 5 19 127) = true := by decide +kernel
theorem c01072 : s01072.all (checked 5 19 127) = true := by decide +kernel
theorem c01073 : s01073.all (checked 5 19 127) = true := by decide +kernel
theorem c01074 : s01074.all (checked 5 19 137) = true := by decide +kernel
theorem c01075 : s01075.all (checked 5 19 137) = true := by decide +kernel
theorem c01076 : s01076.all (checked 5 19 137) = true := by decide +kernel
theorem c01077 : s01077.all (checked 5 19 139) = true := by decide +kernel
theorem c01078 : s01078.all (checked 5 19 139) = true := by decide +kernel
theorem c01079 : s01079.all (checked 5 19 139) = true := by decide +kernel
theorem c01080 : s01080.all (checked 5 19 149) = true := by decide +kernel
theorem c01081 : s01081.all (checked 5 19 149) = true := by decide +kernel
theorem c01082 : s01082.all (checked 5 19 149) = true := by decide +kernel
theorem c01083 : s01083.all (checked 5 19 157) = true := by decide +kernel
theorem c01084 : s01084.all (checked 5 19 157) = true := by decide +kernel
theorem c01085 : s01085.all (checked 5 19 163) = true := by decide +kernel
theorem c01086 : s01086.all (checked 5 19 163) = true := by decide +kernel
theorem c01087 : s01087.all (checked 5 19 167) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g076 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,967,(span_leaf SevenPrefixBounds.e00960 SevenCheckedRows.c00960)⟩
def g077 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,977,(span_leaf SevenPrefixBounds.e00961 SevenCheckedRows.c00961)⟩
def g078 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,983,(span_leaf SevenPrefixBounds.e00962 SevenCheckedRows.c00962)⟩
def g079 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,997,(span_leaf SevenPrefixBounds.e00963 SevenCheckedRows.c00963)⟩
def g080 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,1009,(span_leaf SevenPrefixBounds.e00964 SevenCheckedRows.c00964)⟩
def g081 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,1013,(span_leaf SevenPrefixBounds.e00965 SevenCheckedRows.c00965)⟩
def g082 : GroupCertificate SevenInterval.checked :=
  ⟨5,17,1019,(span_leaf SevenPrefixBounds.e00966 (by rfl))⟩
def g083 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,97,(span_join (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00967 SevenCheckedRows.c00967) (span_leaf SevenPrefixBounds.e00968 SevenCheckedRows.c00968)) (span_join (span_leaf SevenPrefixBounds.e00969 SevenCheckedRows.c00969) (span_leaf SevenPrefixBounds.e00970 SevenCheckedRows.c00970))) (span_join (span_join (span_leaf SevenPrefixBounds.e00971 SevenCheckedRows.c00971) (span_leaf SevenPrefixBounds.e00972 SevenCheckedRows.c00972)) (span_join (span_leaf SevenPrefixBounds.e00973 SevenCheckedRows.c00973) (span_join (span_leaf SevenPrefixBounds.e00974 SevenCheckedRows.c00974) (span_leaf SevenPrefixBounds.e00975 SevenCheckedRows.c00975))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00976 SevenCheckedRows.c00976) (span_leaf SevenPrefixBounds.e00977 SevenCheckedRows.c00977)) (span_join (span_leaf SevenPrefixBounds.e00978 SevenCheckedRows.c00978) (span_leaf SevenPrefixBounds.e00979 SevenCheckedRows.c00979))) (span_join (span_join (span_leaf SevenPrefixBounds.e00980 SevenCheckedRows.c00980) (span_leaf SevenPrefixBounds.e00981 SevenCheckedRows.c00981)) (span_join (span_leaf SevenPrefixBounds.e00982 SevenCheckedRows.c00982) (span_join (span_leaf SevenPrefixBounds.e00983 SevenCheckedRows.c00983) (span_leaf SevenPrefixBounds.e00984 SevenCheckedRows.c00984)))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00985 SevenCheckedRows.c00985) (span_leaf SevenPrefixBounds.e00986 SevenCheckedRows.c00986)) (span_join (span_leaf SevenPrefixBounds.e00987 SevenCheckedRows.c00987) (span_leaf SevenPrefixBounds.e00988 SevenCheckedRows.c00988))) (span_join (span_join (span_leaf SevenPrefixBounds.e00989 SevenCheckedRows.c00989) (span_leaf SevenPrefixBounds.e00990 SevenCheckedRows.c00990)) (span_join (span_leaf SevenPrefixBounds.e00991 SevenCheckedRows.c00991) (span_join (span_leaf SevenPrefixBounds.e00992 SevenCheckedRows.c00992) (span_leaf SevenPrefixBounds.e00993 SevenCheckedRows.c00993))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e00994 SevenCheckedRows.c00994) (span_leaf SevenPrefixBounds.e00995 SevenCheckedRows.c00995)) (span_join (span_leaf SevenPrefixBounds.e00996 SevenCheckedRows.c00996) (span_leaf SevenPrefixBounds.e00997 SevenCheckedRows.c00997))) (span_join (span_join (span_leaf SevenPrefixBounds.e00998 SevenCheckedRows.c00998) (span_leaf SevenPrefixBounds.e00999 SevenCheckedRows.c00999)) (span_join (span_leaf SevenPrefixBounds.e01000 SevenCheckedRows.c01000) (span_join (span_leaf SevenPrefixBounds.e01001 SevenCheckedRows.c01001) (span_leaf SevenPrefixBounds.e01002 SevenCheckedRows.c01002))))))) (span_join (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e01003 SevenCheckedRows.c01003) (span_leaf SevenPrefixBounds.e01004 SevenCheckedRows.c01004)) (span_join (span_leaf SevenPrefixBounds.e01005 SevenCheckedRows.c01005) (span_leaf SevenPrefixBounds.e01006 SevenCheckedRows.c01006))) (span_join (span_join (span_leaf SevenPrefixBounds.e01007 SevenCheckedRows.c01007) (span_leaf SevenPrefixBounds.e01008 SevenCheckedRows.c01008)) (span_join (span_leaf SevenPrefixBounds.e01009 SevenCheckedRows.c01009) (span_join (span_leaf SevenPrefixBounds.e01010 SevenCheckedRows.c01010) (span_leaf SevenPrefixBounds.e01011 SevenCheckedRows.c01011))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e01012 SevenCheckedRows.c01012) (span_leaf SevenPrefixBounds.e01013 SevenCheckedRows.c01013)) (span_join (span_leaf SevenPrefixBounds.e01014 SevenCheckedRows.c01014) (span_leaf SevenPrefixBounds.e01015 SevenCheckedRows.c01015))) (span_join (span_join (span_leaf SevenPrefixBounds.e01016 SevenCheckedRows.c01016) (span_leaf SevenPrefixBounds.e01017 SevenCheckedRows.c01017)) (span_join (span_leaf SevenPrefixBounds.e01018 SevenCheckedRows.c01018) (span_join (span_leaf SevenPrefixBounds.e01019 SevenCheckedRows.c01019) (span_leaf SevenPrefixBounds.e01020 SevenCheckedRows.c01020)))))) (span_join (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e01021 SevenCheckedRows.c01021) (span_leaf SevenPrefixBounds.e01022 SevenCheckedRows.c01022)) (span_join (span_leaf SevenPrefixBounds.e01023 SevenCheckedRows.c01023) (span_leaf SevenPrefixBounds.e01024 SevenCheckedRows.c01024))) (span_join (span_join (span_leaf SevenPrefixBounds.e01025 SevenCheckedRows.c01025) (span_leaf SevenPrefixBounds.e01026 SevenCheckedRows.c01026)) (span_join (span_leaf SevenPrefixBounds.e01027 SevenCheckedRows.c01027) (span_join (span_leaf SevenPrefixBounds.e01028 SevenCheckedRows.c01028) (span_leaf SevenPrefixBounds.e01029 SevenCheckedRows.c01029))))) (span_join (span_join (span_join (span_leaf SevenPrefixBounds.e01030 SevenCheckedRows.c01030) (span_leaf SevenPrefixBounds.e01031 SevenCheckedRows.c01031)) (span_join (span_leaf SevenPrefixBounds.e01032 SevenCheckedRows.c01032) (span_leaf SevenPrefixBounds.e01033 SevenCheckedRows.c01033))) (span_join (span_join (span_leaf SevenPrefixBounds.e01034 SevenCheckedRows.c01034) (span_leaf SevenPrefixBounds.e01035 SevenCheckedRows.c01035)) (span_join (span_leaf SevenPrefixBounds.e01036 SevenCheckedRows.c01036) (span_join (span_leaf SevenPrefixBounds.e01037 SevenCheckedRows.c01037) (span_leaf SevenPrefixBounds.e01038 SevenCheckedRows.c01038))))))))⟩
def g084 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,103,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e01039 SevenCheckedRows.c01039) (span_leaf SevenPrefixBounds.e01040 SevenCheckedRows.c01040)) (span_join (span_leaf SevenPrefixBounds.e01041 SevenCheckedRows.c01041) (span_join (span_leaf SevenPrefixBounds.e01042 SevenCheckedRows.c01042) (span_leaf SevenPrefixBounds.e01043 SevenCheckedRows.c01043)))) (span_join (span_join (span_leaf SevenPrefixBounds.e01044 SevenCheckedRows.c01044) (span_join (span_leaf SevenPrefixBounds.e01045 SevenCheckedRows.c01045) (span_leaf SevenPrefixBounds.e01046 SevenCheckedRows.c01046))) (span_join (span_leaf SevenPrefixBounds.e01047 SevenCheckedRows.c01047) (span_join (span_leaf SevenPrefixBounds.e01048 SevenCheckedRows.c01048) (span_leaf SevenPrefixBounds.e01049 SevenCheckedRows.c01049)))))⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e01088 : slice 5 19 167 481 674 = SevenPrefixNumbers.s01088 := by decide +kernel
theorem e01089 : slice 5 19 173 215 471 = SevenPrefixNumbers.s01089 := by decide +kernel
theorem e01090 : slice 5 19 173 471 644 = SevenPrefixNumbers.s01090 := by decide +kernel
theorem e01091 : slice 5 19 179 206 462 = SevenPrefixNumbers.s01091 := by decide +kernel
theorem e01092 : slice 5 19 179 462 618 = SevenPrefixNumbers.s01092 := by decide +kernel
theorem e01093 : slice 5 19 193 194 450 = SevenPrefixNumbers.s01093 := by decide +kernel
theorem e01094 : slice 5 19 193 450 571 = SevenPrefixNumbers.s01094 := by decide +kernel
theorem e01095 : slice 5 19 197 198 454 = SevenPrefixNumbers.s01095 := by decide +kernel
theorem e01096 : slice 5 19 197 454 559 = SevenPrefixNumbers.s01096 := by decide +kernel
theorem e01097 : slice 5 19 199 200 456 = SevenPrefixNumbers.s01097 := by decide +kernel
theorem e01098 : slice 5 19 199 456 554 = SevenPrefixNumbers.s01098 := by decide +kernel
theorem e01099 : slice 5 19 223 224 480 = SevenPrefixNumbers.s01099 := by decide +kernel
theorem e01100 : slice 5 19 223 480 504 = SevenPrefixNumbers.s01100 := by decide +kernel
theorem e01101 : slice 5 19 227 228 484 = SevenPrefixNumbers.s01101 := by decide +kernel
theorem e01102 : slice 5 19 227 484 497 = SevenPrefixNumbers.s01102 := by decide +kernel
theorem e01103 : slice 5 19 233 234 488 = SevenPrefixNumbers.s01103 := by decide +kernel
theorem e01104 : slice 5 19 239 240 480 = SevenPrefixNumbers.s01104 := by decide +kernel
theorem e01105 : slice 5 19 257 258 458 = SevenPrefixNumbers.s01105 := by decide +kernel
theorem e01106 : slice 5 19 263 264 452 = SevenPrefixNumbers.s01106 := by decide +kernel
theorem e01107 : slice 5 19 269 270 447 = SevenPrefixNumbers.s01107 := by decide +kernel
theorem e01108 : slice 5 19 277 278 440 = SevenPrefixNumbers.s01108 := by decide +kernel
theorem e01109 : slice 5 19 283 284 435 = SevenPrefixNumbers.s01109 := by decide +kernel
theorem e01110 : slice 5 19 293 294 427 = SevenPrefixNumbers.s01110 := by decide +kernel
theorem e01111 : slice 5 19 307 308 418 = SevenPrefixNumbers.s01111 := by decide +kernel
theorem e01112 : slice 5 19 313 314 415 = SevenPrefixNumbers.s01112 := by decide +kernel
theorem e01113 : slice 5 19 317 318 412 = SevenPrefixNumbers.s01113 := by decide +kernel
theorem e01114 : slice 5 19 337 338 402 = SevenPrefixNumbers.s01114 := by decide +kernel
theorem e01115 : slice 5 19 347 348 398 = SevenPrefixNumbers.s01115 := by decide +kernel
theorem e01116 : slice 5 19 349 350 397 = SevenPrefixNumbers.s01116 := by decide +kernel
theorem e01117 : slice 5 19 353 354 395 = SevenPrefixNumbers.s01117 := by decide +kernel
theorem e01118 : slice 5 19 359 360 393 = SevenPrefixNumbers.s01118 := by decide +kernel
theorem e01119 : slice 5 19 367 368 389 = SevenPrefixNumbers.s01119 := by decide +kernel
theorem e01120 : slice 5 19 373 374 387 = SevenPrefixNumbers.s01120 := by decide +kernel
theorem e01121 : slice 5 19 379 380 385 = SevenPrefixNumbers.s01121 := by decide +kernel
theorem e01122 : slice 5 23 53 964 1220 = SevenPrefixNumbers.s01122 := by decide +kernel
theorem e01123 : slice 5 23 53 1220 1476 = SevenPrefixNumbers.s01123 := by decide +kernel
theorem e01124 : slice 5 23 53 1476 1732 = SevenPrefixNumbers.s01124 := by decide +kernel
theorem e01125 : slice 5 23 53 1732 1988 = SevenPrefixNumbers.s01125 := by decide +kernel
theorem e01126 : slice 5 23 53 1988 2244 = SevenPrefixNumbers.s01126 := by decide +kernel
theorem e01127 : slice 5 23 53 2244 2500 = SevenPrefixNumbers.s01127 := by decide +kernel
theorem e01128 : slice 5 23 53 2500 2756 = SevenPrefixNumbers.s01128 := by decide +kernel
theorem e01129 : slice 5 23 53 2756 2891 = SevenPrefixNumbers.s01129 := by decide +kernel
theorem e01130 : slice 5 23 59 335 591 = SevenPrefixNumbers.s01130 := by decide +kernel
theorem e01131 : slice 5 23 59 591 847 = SevenPrefixNumbers.s01131 := by decide +kernel
theorem e01132 : slice 5 23 59 847 1005 = SevenPrefixNumbers.s01132 := by decide +kernel
theorem e01133 : slice 5 23 67 199 455 = SevenPrefixNumbers.s01133 := by decide +kernel
theorem e01134 : slice 5 23 67 455 596 = SevenPrefixNumbers.s01134 := by decide +kernel
theorem e01135 : slice 5 23 73 160 416 = SevenPrefixNumbers.s01135 := by decide +kernel
theorem e01136 : slice 5 23 73 416 479 = SevenPrefixNumbers.s01136 := by decide +kernel
theorem e01137 : slice 5 23 79 137 393 = SevenPrefixNumbers.s01137 := by decide +kernel
theorem e01138 : slice 5 23 79 393 410 = SevenPrefixNumbers.s01138 := by decide +kernel
theorem e01139 : slice 5 23 83 127 379 = SevenPrefixNumbers.s01139 := by decide +kernel
theorem e01140 : slice 5 23 89 115 343 = SevenPrefixNumbers.s01140 := by decide +kernel
theorem e01141 : slice 5 23 97 104 311 = SevenPrefixNumbers.s01141 := by decide +kernel
theorem e01142 : slice 5 23 103 104 292 = SevenPrefixNumbers.s01142 := by decide +kernel
theorem e01143 : slice 5 23 107 108 282 = SevenPrefixNumbers.s01143 := by decide +kernel
theorem e01144 : slice 5 23 109 110 278 = SevenPrefixNumbers.s01144 := by decide +kernel
theorem e01145 : slice 5 23 113 114 270 = SevenPrefixNumbers.s01145 := by decide +kernel
theorem e01146 : slice 5 23 127 128 248 = SevenPrefixNumbers.s01146 := by decide +kernel
theorem e01147 : slice 5 23 137 138 237 = SevenPrefixNumbers.s01147 := by decide +kernel
theorem e01148 : slice 5 23 149 150 227 = SevenPrefixNumbers.s01148 := by decide +kernel
theorem e01149 : slice 5 23 157 158 221 = SevenPrefixNumbers.s01149 := by decide +kernel
theorem e01150 : slice 5 23 163 164 217 = SevenPrefixNumbers.s01150 := by decide +kernel
theorem e01151 : slice 5 23 167 168 215 = SevenPrefixNumbers.s01151 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c01088 : s01088.all (checked 5 19 167) = true := by decide +kernel
theorem c01089 : s01089.all (checked 5 19 173) = true := by decide +kernel
theorem c01090 : s01090.all (checked 5 19 173) = true := by decide +kernel
theorem c01091 : s01091.all (checked 5 19 179) = true := by decide +kernel
theorem c01092 : s01092.all (checked 5 19 179) = true := by decide +kernel
theorem c01093 : s01093.all (checked 5 19 193) = true := by decide +kernel
theorem c01094 : s01094.all (checked 5 19 193) = true := by decide +kernel
theorem c01095 : s01095.all (checked 5 19 197) = true := by decide +kernel
theorem c01096 : s01096.all (checked 5 19 197) = true := by decide +kernel
theorem c01097 : s01097.all (checked 5 19 199) = true := by decide +kernel
theorem c01098 : s01098.all (checked 5 19 199) = true := by decide +kernel
theorem c01099 : s01099.all (checked 5 19 223) = true := by decide +kernel
theorem c01100 : s01100.all (checked 5 19 223) = true := by decide +kernel
theorem c01101 : s01101.all (checked 5 19 227) = true := by decide +kernel
theorem c01102 : s01102.all (checked 5 19 227) = true := by decide +kernel
theorem c01103 : s01103.all (checked 5 19 233) = true := by decide +kernel
theorem c01104 : s01104.all (checked 5 19 239) = true := by decide +kernel
theorem c01105 : s01105.all (checked 5 19 257) = true := by decide +kernel
theorem c01106 : s01106.all (checked 5 19 263) = true := by decide +kernel
theorem c01107 : s01107.all (checked 5 19 269) = true := by decide +kernel
theorem c01108 : s01108.all (checked 5 19 277) = true := by decide +kernel
theorem c01109 : s01109.all (checked 5 19 283) = true := by decide +kernel
theorem c01110 : s01110.all (checked 5 19 293) = true := by decide +kernel
theorem c01111 : s01111.all (checked 5 19 307) = true := by decide +kernel
theorem c01112 : s01112.all (checked 5 19 313) = true := by decide +kernel
theorem c01113 : s01113.all (checked 5 19 317) = true := by decide +kernel
theorem c01114 : s01114.all (checked 5 19 337) = true := by decide +kernel
theorem c01115 : s01115.all (checked 5 19 347) = true := by decide +kernel
theorem c01116 : s01116.all (checked 5 19 349) = true := by decide +kernel
theorem c01117 : s01117.all (checked 5 19 353) = true := by decide +kernel
theorem c01118 : s01118.all (checked 5 19 359) = true := by decide +kernel
theorem c01119 : s01119.all (checked 5 19 367) = true := by decide +kernel
theorem c01120 : s01120.all (checked 5 19 373) = true := by decide +kernel
theorem c01121 : s01121.all (checked 5 19 379) = true := by decide +kernel
theorem c01122 : s01122.all (checked 5 23 53) = true := by decide +kernel
theorem c01123 : s01123.all (checked 5 23 53) = true := by decide +kernel
theorem c01124 : s01124.all (checked 5 23 53) = true := by decide +kernel
theorem c01125 : s01125.all (checked 5 23 53) = true := by decide +kernel
theorem c01126 : s01126.all (checked 5 23 53) = true := by decide +kernel
theorem c01127 : s01127.all (checked 5 23 53) = true := by decide +kernel
theorem c01128 : s01128.all (checked 5 23 53) = true := by decide +kernel
theorem c01129 : s01129.all (checked 5 23 53) = true := by decide +kernel
theorem c01130 : s01130.all (checked 5 23 59) = true := by decide +kernel
theorem c01131 : s01131.all (checked 5 23 59) = true := by decide +kernel
theorem c01132 : s01132.all (checked 5 23 59) = true := by decide +kernel
theorem c01133 : s01133.all (checked 5 23 67) = true := by decide +kernel
theorem c01134 : s01134.all (checked 5 23 67) = true := by decide +kernel
theorem c01135 : s01135.all (checked 5 23 73) = true := by decide +kernel
theorem c01136 : s01136.all (checked 5 23 73) = true := by decide +kernel
theorem c01137 : s01137.all (checked 5 23 79) = true := by decide +kernel
theorem c01138 : s01138.all (checked 5 23 79) = true := by decide +kernel
theorem c01139 : s01139.all (checked 5 23 83) = true := by decide +kernel
theorem c01140 : s01140.all (checked 5 23 89) = true := by decide +kernel
theorem c01141 : s01141.all (checked 5 23 97) = true := by decide +kernel
theorem c01142 : s01142.all (checked 5 23 103) = true := by decide +kernel
theorem c01143 : s01143.all (checked 5 23 107) = true := by decide +kernel
theorem c01144 : s01144.all (checked 5 23 109) = true := by decide +kernel
theorem c01145 : s01145.all (checked 5 23 113) = true := by decide +kernel
theorem c01146 : s01146.all (checked 5 23 127) = true := by decide +kernel
theorem c01147 : s01147.all (checked 5 23 137) = true := by decide +kernel
theorem c01148 : s01148.all (checked 5 23 149) = true := by decide +kernel
theorem c01149 : s01149.all (checked 5 23 157) = true := by decide +kernel
theorem c01150 : s01150.all (checked 5 23 163) = true := by decide +kernel
theorem c01151 : s01151.all (checked 5 23 167) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g085 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,107,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e01050 SevenCheckedRows.c01050) (span_leaf SevenPrefixBounds.e01051 SevenCheckedRows.c01051)) (span_join (span_leaf SevenPrefixBounds.e01052 SevenCheckedRows.c01052) (span_leaf SevenPrefixBounds.e01053 SevenCheckedRows.c01053))) (span_join (span_join (span_leaf SevenPrefixBounds.e01054 SevenCheckedRows.c01054) (span_leaf SevenPrefixBounds.e01055 SevenCheckedRows.c01055)) (span_join (span_leaf SevenPrefixBounds.e01056 SevenCheckedRows.c01056) (span_leaf SevenPrefixBounds.e01057 SevenCheckedRows.c01057))))⟩
def g086 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,109,(span_join (span_join (span_leaf SevenPrefixBounds.e01058 SevenCheckedRows.c01058) (span_join (span_leaf SevenPrefixBounds.e01059 SevenCheckedRows.c01059) (span_leaf SevenPrefixBounds.e01060 SevenCheckedRows.c01060))) (span_join (span_join (span_leaf SevenPrefixBounds.e01061 SevenCheckedRows.c01061) (span_leaf SevenPrefixBounds.e01062 SevenCheckedRows.c01062)) (span_join (span_leaf SevenPrefixBounds.e01063 SevenCheckedRows.c01063) (span_leaf SevenPrefixBounds.e01064 SevenCheckedRows.c01064))))⟩
def g087 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,113,(span_join (span_join (span_leaf SevenPrefixBounds.e01065 SevenCheckedRows.c01065) (span_leaf SevenPrefixBounds.e01066 SevenCheckedRows.c01066)) (span_join (span_leaf SevenPrefixBounds.e01067 SevenCheckedRows.c01067) (span_join (span_leaf SevenPrefixBounds.e01068 SevenCheckedRows.c01068) (span_leaf SevenPrefixBounds.e01069 SevenCheckedRows.c01069))))⟩
def g088 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,127,(span_join (span_join (span_leaf SevenPrefixBounds.e01070 SevenCheckedRows.c01070) (span_leaf SevenPrefixBounds.e01071 SevenCheckedRows.c01071)) (span_join (span_leaf SevenPrefixBounds.e01072 SevenCheckedRows.c01072) (span_leaf SevenPrefixBounds.e01073 SevenCheckedRows.c01073)))⟩
def g089 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,137,(span_join (span_leaf SevenPrefixBounds.e01074 SevenCheckedRows.c01074) (span_join (span_leaf SevenPrefixBounds.e01075 SevenCheckedRows.c01075) (span_leaf SevenPrefixBounds.e01076 SevenCheckedRows.c01076)))⟩
def g090 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,139,(span_join (span_leaf SevenPrefixBounds.e01077 SevenCheckedRows.c01077) (span_join (span_leaf SevenPrefixBounds.e01078 SevenCheckedRows.c01078) (span_leaf SevenPrefixBounds.e01079 SevenCheckedRows.c01079)))⟩
def g091 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,149,(span_join (span_leaf SevenPrefixBounds.e01080 SevenCheckedRows.c01080) (span_join (span_leaf SevenPrefixBounds.e01081 SevenCheckedRows.c01081) (span_leaf SevenPrefixBounds.e01082 SevenCheckedRows.c01082)))⟩
def g092 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,157,(span_join (span_leaf SevenPrefixBounds.e01083 SevenCheckedRows.c01083) (span_leaf SevenPrefixBounds.e01084 SevenCheckedRows.c01084))⟩
def g093 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,163,(span_join (span_leaf SevenPrefixBounds.e01085 SevenCheckedRows.c01085) (span_leaf SevenPrefixBounds.e01086 SevenCheckedRows.c01086))⟩
def g094 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,167,(span_join (span_leaf SevenPrefixBounds.e01087 SevenCheckedRows.c01087) (span_leaf SevenPrefixBounds.e01088 SevenCheckedRows.c01088))⟩
def g095 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,173,(span_join (span_leaf SevenPrefixBounds.e01089 SevenCheckedRows.c01089) (span_leaf SevenPrefixBounds.e01090 SevenCheckedRows.c01090))⟩
def g096 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,179,(span_join (span_leaf SevenPrefixBounds.e01091 SevenCheckedRows.c01091) (span_leaf SevenPrefixBounds.e01092 SevenCheckedRows.c01092))⟩
def g097 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,193,(span_join (span_leaf SevenPrefixBounds.e01093 SevenCheckedRows.c01093) (span_leaf SevenPrefixBounds.e01094 SevenCheckedRows.c01094))⟩
def g098 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,197,(span_join (span_leaf SevenPrefixBounds.e01095 SevenCheckedRows.c01095) (span_leaf SevenPrefixBounds.e01096 SevenCheckedRows.c01096))⟩
def g099 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,199,(span_join (span_leaf SevenPrefixBounds.e01097 SevenCheckedRows.c01097) (span_leaf SevenPrefixBounds.e01098 SevenCheckedRows.c01098))⟩
def g100 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,223,(span_join (span_leaf SevenPrefixBounds.e01099 SevenCheckedRows.c01099) (span_leaf SevenPrefixBounds.e01100 SevenCheckedRows.c01100))⟩
def g101 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,227,(span_join (span_leaf SevenPrefixBounds.e01101 SevenCheckedRows.c01101) (span_leaf SevenPrefixBounds.e01102 SevenCheckedRows.c01102))⟩
def g102 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,233,(span_leaf SevenPrefixBounds.e01103 SevenCheckedRows.c01103)⟩
def g103 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,239,(span_leaf SevenPrefixBounds.e01104 SevenCheckedRows.c01104)⟩
def g104 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,257,(span_leaf SevenPrefixBounds.e01105 SevenCheckedRows.c01105)⟩
def g105 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,263,(span_leaf SevenPrefixBounds.e01106 SevenCheckedRows.c01106)⟩
def g106 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,269,(span_leaf SevenPrefixBounds.e01107 SevenCheckedRows.c01107)⟩
def g107 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,277,(span_leaf SevenPrefixBounds.e01108 SevenCheckedRows.c01108)⟩
def g108 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,283,(span_leaf SevenPrefixBounds.e01109 SevenCheckedRows.c01109)⟩
def g109 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,293,(span_leaf SevenPrefixBounds.e01110 SevenCheckedRows.c01110)⟩
def g110 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,307,(span_leaf SevenPrefixBounds.e01111 SevenCheckedRows.c01111)⟩
def g111 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,313,(span_leaf SevenPrefixBounds.e01112 SevenCheckedRows.c01112)⟩
def g112 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,317,(span_leaf SevenPrefixBounds.e01113 SevenCheckedRows.c01113)⟩
def g113 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,337,(span_leaf SevenPrefixBounds.e01114 SevenCheckedRows.c01114)⟩
def g114 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,347,(span_leaf SevenPrefixBounds.e01115 SevenCheckedRows.c01115)⟩
def g115 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,349,(span_leaf SevenPrefixBounds.e01116 SevenCheckedRows.c01116)⟩
def g116 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,353,(span_leaf SevenPrefixBounds.e01117 SevenCheckedRows.c01117)⟩
def g117 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,359,(span_leaf SevenPrefixBounds.e01118 SevenCheckedRows.c01118)⟩
def g118 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,367,(span_leaf SevenPrefixBounds.e01119 SevenCheckedRows.c01119)⟩
def g119 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,373,(span_leaf SevenPrefixBounds.e01120 SevenCheckedRows.c01120)⟩
def g120 : GroupCertificate SevenInterval.checked :=
  ⟨5,19,379,(span_leaf SevenPrefixBounds.e01121 SevenCheckedRows.c01121)⟩
def g121 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,53,(span_join (span_join (span_join (span_leaf SevenPrefixBounds.e01122 SevenCheckedRows.c01122) (span_leaf SevenPrefixBounds.e01123 SevenCheckedRows.c01123)) (span_join (span_leaf SevenPrefixBounds.e01124 SevenCheckedRows.c01124) (span_leaf SevenPrefixBounds.e01125 SevenCheckedRows.c01125))) (span_join (span_join (span_leaf SevenPrefixBounds.e01126 SevenCheckedRows.c01126) (span_leaf SevenPrefixBounds.e01127 SevenCheckedRows.c01127)) (span_join (span_leaf SevenPrefixBounds.e01128 SevenCheckedRows.c01128) (span_leaf SevenPrefixBounds.e01129 SevenCheckedRows.c01129))))⟩
def g122 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,59,(span_join (span_leaf SevenPrefixBounds.e01130 SevenCheckedRows.c01130) (span_join (span_leaf SevenPrefixBounds.e01131 SevenCheckedRows.c01131) (span_leaf SevenPrefixBounds.e01132 SevenCheckedRows.c01132)))⟩
def g123 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,67,(span_join (span_leaf SevenPrefixBounds.e01133 SevenCheckedRows.c01133) (span_leaf SevenPrefixBounds.e01134 SevenCheckedRows.c01134))⟩
def g124 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,73,(span_join (span_leaf SevenPrefixBounds.e01135 SevenCheckedRows.c01135) (span_leaf SevenPrefixBounds.e01136 SevenCheckedRows.c01136))⟩
def g125 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,79,(span_join (span_leaf SevenPrefixBounds.e01137 SevenCheckedRows.c01137) (span_leaf SevenPrefixBounds.e01138 SevenCheckedRows.c01138))⟩
def g126 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,83,(span_leaf SevenPrefixBounds.e01139 SevenCheckedRows.c01139)⟩
def g127 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,89,(span_leaf SevenPrefixBounds.e01140 SevenCheckedRows.c01140)⟩
def g128 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,97,(span_leaf SevenPrefixBounds.e01141 SevenCheckedRows.c01141)⟩
def g129 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,103,(span_leaf SevenPrefixBounds.e01142 SevenCheckedRows.c01142)⟩
def g130 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,107,(span_leaf SevenPrefixBounds.e01143 SevenCheckedRows.c01143)⟩
def g131 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,109,(span_leaf SevenPrefixBounds.e01144 SevenCheckedRows.c01144)⟩
def g132 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,113,(span_leaf SevenPrefixBounds.e01145 SevenCheckedRows.c01145)⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e01152 : slice 5 23 173 174 212 = SevenPrefixNumbers.s01152 := by decide +kernel
theorem e01153 : slice 5 23 179 180 209 = SevenPrefixNumbers.s01153 := by decide +kernel
theorem e01154 : slice 5 23 193 194 203 = SevenPrefixNumbers.s01154 := by decide +kernel
theorem e01155 : slice 5 23 197 198 202 = SevenPrefixNumbers.s01155 := by decide +kernel
theorem e01156 : slice 5 23 199 200 201 = SevenPrefixNumbers.s01156 := by decide +kernel
theorem e01157 : slice 5 29 37 489 745 = SevenPrefixNumbers.s01157 := by decide +kernel
theorem e01158 : slice 5 29 37 745 1001 = SevenPrefixNumbers.s01158 := by decide +kernel
theorem e01159 : slice 5 29 37 1001 1257 = SevenPrefixNumbers.s01159 := by decide +kernel
theorem e01160 : slice 5 29 37 1257 1467 = SevenPrefixNumbers.s01160 := by decide +kernel
theorem e01161 : slice 5 29 43 170 426 = SevenPrefixNumbers.s01161 := by decide +kernel
theorem e01162 : slice 5 29 43 426 509 = SevenPrefixNumbers.s01162 := by decide +kernel
theorem e01163 : slice 5 29 47 127 380 = SevenPrefixNumbers.s01163 := by decide +kernel
theorem e01164 : slice 5 29 53 97 290 = SevenPrefixNumbers.s01164 := by decide +kernel
theorem e01165 : slice 5 29 67 70 210 = SevenPrefixNumbers.s01165 := by decide +kernel
theorem e01166 : slice 5 29 73 74 194 = SevenPrefixNumbers.s01166 := by decide +kernel
theorem e01167 : slice 5 29 79 80 182 = SevenPrefixNumbers.s01167 := by decide +kernel
theorem e01168 : slice 5 29 83 84 175 = SevenPrefixNumbers.s01168 := by decide +kernel
theorem e01169 : slice 5 29 89 90 167 = SevenPrefixNumbers.s01169 := by decide +kernel
theorem e01170 : slice 5 29 97 98 159 = SevenPrefixNumbers.s01170 := by decide +kernel
theorem e01171 : slice 5 29 103 104 154 = SevenPrefixNumbers.s01171 := by decide +kernel
theorem e01172 : slice 5 29 107 108 152 = SevenPrefixNumbers.s01172 := by decide +kernel
theorem e01173 : slice 5 29 109 110 150 = SevenPrefixNumbers.s01173 := by decide +kernel
theorem e01174 : slice 5 29 113 114 148 = SevenPrefixNumbers.s01174 := by decide +kernel
theorem e01175 : slice 5 29 127 128 141 = SevenPrefixNumbers.s01175 := by decide +kernel
theorem e01176 : slice 5 37 43 74 222 = SevenPrefixNumbers.s01176 := by decide +kernel
theorem e01177 : slice 5 37 47 65 194 = SevenPrefixNumbers.s01177 := by decide +kernel
theorem e01178 : slice 5 37 53 56 168 = SevenPrefixNumbers.s01178 := by decide +kernel
theorem e01179 : slice 5 37 59 60 152 = SevenPrefixNumbers.s01179 := by decide +kernel
theorem e01180 : slice 5 37 67 68 138 = SevenPrefixNumbers.s01180 := by decide +kernel
theorem e01181 : slice 5 37 73 74 131 = SevenPrefixNumbers.s01181 := by decide +kernel
theorem e01182 : slice 5 37 79 80 125 = SevenPrefixNumbers.s01182 := by decide +kernel
theorem e01183 : slice 5 37 83 84 122 = SevenPrefixNumbers.s01183 := by decide +kernel
theorem e01184 : slice 5 37 89 90 118 = SevenPrefixNumbers.s01184 := by decide +kernel
theorem e01185 : slice 5 37 97 98 114 = SevenPrefixNumbers.s01185 := by decide +kernel
theorem e01186 : slice 5 37 103 104 112 = SevenPrefixNumbers.s01186 := by decide +kernel
theorem e01187 : slice 5 37 107 108 110 = SevenPrefixNumbers.s01187 := by decide +kernel
theorem e01188 : slice 5 43 47 52 156 = SevenPrefixNumbers.s01188 := by decide +kernel
theorem e01189 : slice 5 43 53 54 139 = SevenPrefixNumbers.s01189 := by decide +kernel
theorem e01190 : slice 5 43 59 60 127 = SevenPrefixNumbers.s01190 := by decide +kernel
theorem e01191 : slice 5 43 67 68 118 = SevenPrefixNumbers.s01191 := by decide +kernel
theorem e01192 : slice 5 43 73 74 112 = SevenPrefixNumbers.s01192 := by decide +kernel
theorem e01193 : slice 5 43 79 80 108 = SevenPrefixNumbers.s01193 := by decide +kernel
theorem e01194 : slice 5 43 83 84 106 = SevenPrefixNumbers.s01194 := by decide +kernel
theorem e01195 : slice 5 43 89 90 103 = SevenPrefixNumbers.s01195 := by decide +kernel
theorem e01196 : slice 5 43 97 98 100 = SevenPrefixNumbers.s01196 := by decide +kernel
theorem e01197 : slice 5 47 53 54 127 = SevenPrefixNumbers.s01197 := by decide +kernel
theorem e01198 : slice 5 47 59 60 118 = SevenPrefixNumbers.s01198 := by decide +kernel
theorem e01199 : slice 5 47 67 68 109 = SevenPrefixNumbers.s01199 := by decide +kernel
theorem e01200 : slice 5 47 73 74 105 = SevenPrefixNumbers.s01200 := by decide +kernel
theorem e01201 : slice 5 47 79 80 101 = SevenPrefixNumbers.s01201 := by decide +kernel
theorem e01202 : slice 5 47 83 84 99 = SevenPrefixNumbers.s01202 := by decide +kernel
theorem e01203 : slice 5 47 89 90 97 = SevenPrefixNumbers.s01203 := by decide +kernel
theorem e01204 : slice 5 53 59 60 108 = SevenPrefixNumbers.s01204 := by decide +kernel
theorem e01205 : slice 5 53 67 68 101 = SevenPrefixNumbers.s01205 := by decide +kernel
theorem e01206 : slice 5 53 73 74 97 = SevenPrefixNumbers.s01206 := by decide +kernel
theorem e01207 : slice 5 53 79 80 94 = SevenPrefixNumbers.s01207 := by decide +kernel
theorem e01208 : slice 5 53 83 84 92 = SevenPrefixNumbers.s01208 := by decide +kernel
theorem e01209 : slice 5 59 67 68 95 = SevenPrefixNumbers.s01209 := by decide +kernel
theorem e01210 : slice 5 59 73 74 91 = SevenPrefixNumbers.s01210 := by decide +kernel
theorem e01211 : slice 5 59 79 80 88 = SevenPrefixNumbers.s01211 := by decide +kernel
theorem e01212 : slice 5 59 83 84 87 = SevenPrefixNumbers.s01212 := by decide +kernel
theorem e01213 : slice 5 67 73 74 86 = SevenPrefixNumbers.s01213 := by decide +kernel
theorem e01214 : slice 5 67 79 80 84 = SevenPrefixNumbers.s01214 := by decide +kernel
theorem e01215 : slice 5 73 79 80 81 = SevenPrefixNumbers.s01215 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem e01216 : slice 7 11 31 185 441 = SevenPrefixNumbers.s01216 := by decide +kernel
theorem e01217 : slice 7 11 31 441 554 = SevenPrefixNumbers.s01217 := by decide +kernel
theorem e01218 : slice 7 11 37 93 279 = SevenPrefixNumbers.s01218 := by decide +kernel
theorem e01219 : slice 7 11 41 75 224 = SevenPrefixNumbers.s01219 := by decide +kernel
theorem e01220 : slice 7 11 47 61 181 = SevenPrefixNumbers.s01220 := by decide +kernel
theorem e01221 : slice 7 11 53 54 158 = SevenPrefixNumbers.s01221 := by decide +kernel
theorem e01222 : slice 7 11 59 60 144 = SevenPrefixNumbers.s01222 := by decide +kernel
theorem e01223 : slice 7 11 61 62 140 = SevenPrefixNumbers.s01223 := by decide +kernel
theorem e01224 : slice 7 11 73 74 125 = SevenPrefixNumbers.s01224 := by decide +kernel
theorem e01225 : slice 7 11 79 80 120 = SevenPrefixNumbers.s01225 := by decide +kernel
theorem e01226 : slice 7 11 83 84 117 = SevenPrefixNumbers.s01226 := by decide +kernel
theorem e01227 : slice 7 11 97 98 110 = SevenPrefixNumbers.s01227 := by decide +kernel
theorem e01228 : slice 7 11 101 102 108 = SevenPrefixNumbers.s01228 := by decide +kernel
theorem e01229 : slice 7 11 103 104 107 = SevenPrefixNumbers.s01229 := by decide +kernel
theorem e01230 : slice 7 13 23 112 334 = SevenPrefixNumbers.s01230 := by decide +kernel
theorem e01231 : slice 7 13 31 49 147 = SevenPrefixNumbers.s01231 := by decide +kernel
theorem e01232 : slice 7 13 37 39 117 = SevenPrefixNumbers.s01232 := by decide +kernel
theorem e01233 : slice 7 13 41 42 106 = SevenPrefixNumbers.s01233 := by decide +kernel
theorem e01234 : slice 7 13 47 48 96 = SevenPrefixNumbers.s01234 := by decide +kernel
theorem e01235 : slice 7 13 59 60 84 = SevenPrefixNumbers.s01235 := by decide +kernel
theorem e01236 : slice 7 13 61 62 83 = SevenPrefixNumbers.s01236 := by decide +kernel
theorem e01237 : slice 7 13 67 68 80 = SevenPrefixNumbers.s01237 := by decide +kernel
theorem e01238 : slice 7 13 73 74 78 = SevenPrefixNumbers.s01238 := by decide +kernel
theorem e01239 : slice 7 17 19 54 161 = SevenPrefixNumbers.s01239 := by decide +kernel
theorem e01240 : slice 7 17 23 36 107 = SevenPrefixNumbers.s01240 := by decide +kernel
theorem e01241 : slice 7 17 31 32 77 = SevenPrefixNumbers.s01241 := by decide +kernel
theorem e01242 : slice 7 17 37 38 68 = SevenPrefixNumbers.s01242 := by decide +kernel
theorem e01243 : slice 7 17 41 42 64 = SevenPrefixNumbers.s01243 := by decide +kernel
theorem e01244 : slice 7 17 47 48 60 = SevenPrefixNumbers.s01244 := by decide +kernel
theorem e01245 : slice 7 17 53 54 58 = SevenPrefixNumbers.s01245 := by decide +kernel
theorem e01246 : slice 7 19 23 30 88 = SevenPrefixNumbers.s01246 := by decide +kernel
theorem e01247 : slice 7 19 31 32 66 = SevenPrefixNumbers.s01247 := by decide +kernel
theorem e01248 : slice 7 19 37 38 60 = SevenPrefixNumbers.s01248 := by decide +kernel
theorem e01249 : slice 7 19 41 42 57 = SevenPrefixNumbers.s01249 := by decide +kernel
theorem e01250 : slice 7 19 47 48 54 = SevenPrefixNumbers.s01250 := by decide +kernel
theorem e01251 : slice 7 23 31 32 55 = SevenPrefixNumbers.s01251 := by decide +kernel
theorem e01252 : slice 7 23 37 38 51 = SevenPrefixNumbers.s01252 := by decide +kernel
theorem e01253 : slice 7 23 41 42 49 = SevenPrefixNumbers.s01253 := by decide +kernel
theorem e01254 : slice 7 31 37 38 43 = SevenPrefixNumbers.s01254 := by decide +kernel
theorem e01255 : slice 11 13 17 20 60 = SevenPrefixNumbers.s01255 := by decide +kernel
theorem e01256 : slice 11 13 19 20 54 = SevenPrefixNumbers.s01256 := by decide +kernel
theorem e01257 : slice 11 13 29 30 41 = SevenPrefixNumbers.s01257 := by decide +kernel
theorem e01258 : slice 11 13 31 32 40 = SevenPrefixNumbers.s01258 := by decide +kernel
theorem e01259 : slice 11 17 19 20 41 = SevenPrefixNumbers.s01259 := by decide +kernel
theorem e01260 : slice 11 17 29 30 33 = SevenPrefixNumbers.s01260 := by decide +kernel
theorem e01261 : slice 11 19 29 30 31 = SevenPrefixNumbers.s01261 := by decide +kernel
theorem e01262 : slice 13 17 19 20 34 = SevenPrefixNumbers.s01262 := by decide +kernel
theorem e01263 : slice 13 17 23 24 31 = SevenPrefixNumbers.s01263 := by decide +kernel
theorem e01264 : slice 13 19 23 24 30 = SevenPrefixNumbers.s01264 := by decide +kernel
theorem e01265 : slice 17 19 23 24 25 = SevenPrefixNumbers.s01265 := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenPrefixBounds

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c01152 : s01152.all (checked 5 23 173) = true := by decide +kernel
theorem c01153 : s01153.all (checked 5 23 179) = true := by decide +kernel
theorem c01154 : s01154.all (checked 5 23 193) = true := by decide +kernel
theorem c01155 : s01155.all (checked 5 23 197) = true := by decide +kernel
theorem c01157 : s01157.all (checked 5 29 37) = true := by decide +kernel
theorem c01158 : s01158.all (checked 5 29 37) = true := by decide +kernel
theorem c01159 : s01159.all (checked 5 29 37) = true := by decide +kernel
theorem c01160 : s01160.all (checked 5 29 37) = true := by decide +kernel
theorem c01161 : s01161.all (checked 5 29 43) = true := by decide +kernel
theorem c01162 : s01162.all (checked 5 29 43) = true := by decide +kernel
theorem c01163 : s01163.all (checked 5 29 47) = true := by decide +kernel
theorem c01164 : s01164.all (checked 5 29 53) = true := by decide +kernel
theorem c01165 : s01165.all (checked 5 29 67) = true := by decide +kernel
theorem c01166 : s01166.all (checked 5 29 73) = true := by decide +kernel
theorem c01167 : s01167.all (checked 5 29 79) = true := by decide +kernel
theorem c01168 : s01168.all (checked 5 29 83) = true := by decide +kernel
theorem c01169 : s01169.all (checked 5 29 89) = true := by decide +kernel
theorem c01170 : s01170.all (checked 5 29 97) = true := by decide +kernel
theorem c01171 : s01171.all (checked 5 29 103) = true := by decide +kernel
theorem c01172 : s01172.all (checked 5 29 107) = true := by decide +kernel
theorem c01173 : s01173.all (checked 5 29 109) = true := by decide +kernel
theorem c01174 : s01174.all (checked 5 29 113) = true := by decide +kernel
theorem c01175 : s01175.all (checked 5 29 127) = true := by decide +kernel
theorem c01176 : s01176.all (checked 5 37 43) = true := by decide +kernel
theorem c01177 : s01177.all (checked 5 37 47) = true := by decide +kernel
theorem c01178 : s01178.all (checked 5 37 53) = true := by decide +kernel
theorem c01179 : s01179.all (checked 5 37 59) = true := by decide +kernel
theorem c01180 : s01180.all (checked 5 37 67) = true := by decide +kernel
theorem c01181 : s01181.all (checked 5 37 73) = true := by decide +kernel
theorem c01182 : s01182.all (checked 5 37 79) = true := by decide +kernel
theorem c01183 : s01183.all (checked 5 37 83) = true := by decide +kernel
theorem c01184 : s01184.all (checked 5 37 89) = true := by decide +kernel
theorem c01185 : s01185.all (checked 5 37 97) = true := by decide +kernel
theorem c01186 : s01186.all (checked 5 37 103) = true := by decide +kernel
theorem c01188 : s01188.all (checked 5 43 47) = true := by decide +kernel
theorem c01189 : s01189.all (checked 5 43 53) = true := by decide +kernel
theorem c01190 : s01190.all (checked 5 43 59) = true := by decide +kernel
theorem c01191 : s01191.all (checked 5 43 67) = true := by decide +kernel
theorem c01192 : s01192.all (checked 5 43 73) = true := by decide +kernel
theorem c01193 : s01193.all (checked 5 43 79) = true := by decide +kernel
theorem c01194 : s01194.all (checked 5 43 83) = true := by decide +kernel
theorem c01195 : s01195.all (checked 5 43 89) = true := by decide +kernel
theorem c01197 : s01197.all (checked 5 47 53) = true := by decide +kernel
theorem c01198 : s01198.all (checked 5 47 59) = true := by decide +kernel
theorem c01199 : s01199.all (checked 5 47 67) = true := by decide +kernel
theorem c01200 : s01200.all (checked 5 47 73) = true := by decide +kernel
theorem c01201 : s01201.all (checked 5 47 79) = true := by decide +kernel
theorem c01202 : s01202.all (checked 5 47 83) = true := by decide +kernel
theorem c01204 : s01204.all (checked 5 53 59) = true := by decide +kernel
theorem c01205 : s01205.all (checked 5 53 67) = true := by decide +kernel
theorem c01206 : s01206.all (checked 5 53 73) = true := by decide +kernel
theorem c01207 : s01207.all (checked 5 53 79) = true := by decide +kernel
theorem c01208 : s01208.all (checked 5 53 83) = true := by decide +kernel
theorem c01209 : s01209.all (checked 5 59 67) = true := by decide +kernel
theorem c01210 : s01210.all (checked 5 59 73) = true := by decide +kernel
theorem c01211 : s01211.all (checked 5 59 79) = true := by decide +kernel
theorem c01213 : s01213.all (checked 5 67 73) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

open SevenPrefixNumbers SevenInterval

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem c01216 : s01216.all (checked 7 11 31) = true := by decide +kernel
theorem c01217 : s01217.all (checked 7 11 31) = true := by decide +kernel
theorem c01218 : s01218.all (checked 7 11 37) = true := by decide +kernel
theorem c01219 : s01219.all (checked 7 11 41) = true := by decide +kernel
theorem c01220 : s01220.all (checked 7 11 47) = true := by decide +kernel
theorem c01221 : s01221.all (checked 7 11 53) = true := by decide +kernel
theorem c01222 : s01222.all (checked 7 11 59) = true := by decide +kernel
theorem c01223 : s01223.all (checked 7 11 61) = true := by decide +kernel
theorem c01224 : s01224.all (checked 7 11 73) = true := by decide +kernel
theorem c01225 : s01225.all (checked 7 11 79) = true := by decide +kernel
theorem c01226 : s01226.all (checked 7 11 83) = true := by decide +kernel
theorem c01227 : s01227.all (checked 7 11 97) = true := by decide +kernel
theorem c01228 : s01228.all (checked 7 11 101) = true := by decide +kernel
theorem c01230 : s01230.all (checked 7 13 23) = true := by decide +kernel
theorem c01231 : s01231.all (checked 7 13 31) = true := by decide +kernel
theorem c01232 : s01232.all (checked 7 13 37) = true := by decide +kernel
theorem c01233 : s01233.all (checked 7 13 41) = true := by decide +kernel
theorem c01234 : s01234.all (checked 7 13 47) = true := by decide +kernel
theorem c01235 : s01235.all (checked 7 13 59) = true := by decide +kernel
theorem c01236 : s01236.all (checked 7 13 61) = true := by decide +kernel
theorem c01237 : s01237.all (checked 7 13 67) = true := by decide +kernel
theorem c01239 : s01239.all (checked 7 17 19) = true := by decide +kernel
theorem c01240 : s01240.all (checked 7 17 23) = true := by decide +kernel
theorem c01241 : s01241.all (checked 7 17 31) = true := by decide +kernel
theorem c01242 : s01242.all (checked 7 17 37) = true := by decide +kernel
theorem c01243 : s01243.all (checked 7 17 41) = true := by decide +kernel
theorem c01244 : s01244.all (checked 7 17 47) = true := by decide +kernel
theorem c01246 : s01246.all (checked 7 19 23) = true := by decide +kernel
theorem c01247 : s01247.all (checked 7 19 31) = true := by decide +kernel
theorem c01248 : s01248.all (checked 7 19 37) = true := by decide +kernel
theorem c01249 : s01249.all (checked 7 19 41) = true := by decide +kernel
theorem c01251 : s01251.all (checked 7 23 31) = true := by decide +kernel
theorem c01252 : s01252.all (checked 7 23 37) = true := by decide +kernel
theorem c01254 : s01254.all (checked 7 31 37) = true := by decide +kernel
theorem c01255 : s01255.all (checked 11 13 17) = true := by decide +kernel
theorem c01256 : s01256.all (checked 11 13 19) = true := by decide +kernel
theorem c01257 : s01257.all (checked 11 13 29) = true := by decide +kernel
theorem c01258 : s01258.all (checked 11 13 31) = true := by decide +kernel
theorem c01259 : s01259.all (checked 11 17 19) = true := by decide +kernel
theorem c01260 : s01260.all (checked 11 17 29) = true := by decide +kernel
theorem c01262 : s01262.all (checked 13 17 19) = true := by decide +kernel
theorem c01263 : s01263.all (checked 13 17 23) = true := by decide +kernel

end OddPerfectResearch.PrimitiveRadical.SevenCheckedRows

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g133 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,127,(span_leaf SevenPrefixBounds.e01146 SevenCheckedRows.c01146)⟩
def g134 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,137,(span_leaf SevenPrefixBounds.e01147 SevenCheckedRows.c01147)⟩
def g135 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,149,(span_leaf SevenPrefixBounds.e01148 SevenCheckedRows.c01148)⟩
def g136 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,157,(span_leaf SevenPrefixBounds.e01149 SevenCheckedRows.c01149)⟩
def g137 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,163,(span_leaf SevenPrefixBounds.e01150 SevenCheckedRows.c01150)⟩
def g138 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,167,(span_leaf SevenPrefixBounds.e01151 SevenCheckedRows.c01151)⟩
def g139 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,173,(span_leaf SevenPrefixBounds.e01152 SevenCheckedRows.c01152)⟩
def g140 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,179,(span_leaf SevenPrefixBounds.e01153 SevenCheckedRows.c01153)⟩
def g141 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,193,(span_leaf SevenPrefixBounds.e01154 SevenCheckedRows.c01154)⟩
def g142 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,197,(span_leaf SevenPrefixBounds.e01155 SevenCheckedRows.c01155)⟩
def g143 : GroupCertificate SevenInterval.checked :=
  ⟨5,23,199,(span_leaf SevenPrefixBounds.e01156 (by rfl))⟩
def g144 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,37,(span_join (span_join (span_leaf SevenPrefixBounds.e01157 SevenCheckedRows.c01157) (span_leaf SevenPrefixBounds.e01158 SevenCheckedRows.c01158)) (span_join (span_leaf SevenPrefixBounds.e01159 SevenCheckedRows.c01159) (span_leaf SevenPrefixBounds.e01160 SevenCheckedRows.c01160)))⟩
def g145 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,43,(span_join (span_leaf SevenPrefixBounds.e01161 SevenCheckedRows.c01161) (span_leaf SevenPrefixBounds.e01162 SevenCheckedRows.c01162))⟩
def g146 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,47,(span_leaf SevenPrefixBounds.e01163 SevenCheckedRows.c01163)⟩
def g147 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,53,(span_leaf SevenPrefixBounds.e01164 SevenCheckedRows.c01164)⟩
def g148 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,67,(span_leaf SevenPrefixBounds.e01165 SevenCheckedRows.c01165)⟩
def g149 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,73,(span_leaf SevenPrefixBounds.e01166 SevenCheckedRows.c01166)⟩
def g150 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,79,(span_leaf SevenPrefixBounds.e01167 SevenCheckedRows.c01167)⟩
def g151 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,83,(span_leaf SevenPrefixBounds.e01168 SevenCheckedRows.c01168)⟩
def g152 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,89,(span_leaf SevenPrefixBounds.e01169 SevenCheckedRows.c01169)⟩
def g153 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,97,(span_leaf SevenPrefixBounds.e01170 SevenCheckedRows.c01170)⟩
def g154 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,103,(span_leaf SevenPrefixBounds.e01171 SevenCheckedRows.c01171)⟩
def g155 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,107,(span_leaf SevenPrefixBounds.e01172 SevenCheckedRows.c01172)⟩
def g156 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,109,(span_leaf SevenPrefixBounds.e01173 SevenCheckedRows.c01173)⟩
def g157 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,113,(span_leaf SevenPrefixBounds.e01174 SevenCheckedRows.c01174)⟩
def g158 : GroupCertificate SevenInterval.checked :=
  ⟨5,29,127,(span_leaf SevenPrefixBounds.e01175 SevenCheckedRows.c01175)⟩
def g159 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,43,(span_leaf SevenPrefixBounds.e01176 SevenCheckedRows.c01176)⟩
def g160 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,47,(span_leaf SevenPrefixBounds.e01177 SevenCheckedRows.c01177)⟩
def g161 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,53,(span_leaf SevenPrefixBounds.e01178 SevenCheckedRows.c01178)⟩
def g162 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,59,(span_leaf SevenPrefixBounds.e01179 SevenCheckedRows.c01179)⟩
def g163 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,67,(span_leaf SevenPrefixBounds.e01180 SevenCheckedRows.c01180)⟩
def g164 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,73,(span_leaf SevenPrefixBounds.e01181 SevenCheckedRows.c01181)⟩
def g165 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,79,(span_leaf SevenPrefixBounds.e01182 SevenCheckedRows.c01182)⟩
def g166 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,83,(span_leaf SevenPrefixBounds.e01183 SevenCheckedRows.c01183)⟩
def g167 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,89,(span_leaf SevenPrefixBounds.e01184 SevenCheckedRows.c01184)⟩
def g168 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,97,(span_leaf SevenPrefixBounds.e01185 SevenCheckedRows.c01185)⟩
def g169 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,103,(span_leaf SevenPrefixBounds.e01186 SevenCheckedRows.c01186)⟩
def g170 : GroupCertificate SevenInterval.checked :=
  ⟨5,37,107,(span_leaf SevenPrefixBounds.e01187 (by rfl))⟩
def g171 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,47,(span_leaf SevenPrefixBounds.e01188 SevenCheckedRows.c01188)⟩
def g172 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,53,(span_leaf SevenPrefixBounds.e01189 SevenCheckedRows.c01189)⟩
def g173 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,59,(span_leaf SevenPrefixBounds.e01190 SevenCheckedRows.c01190)⟩
def g174 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,67,(span_leaf SevenPrefixBounds.e01191 SevenCheckedRows.c01191)⟩
def g175 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,73,(span_leaf SevenPrefixBounds.e01192 SevenCheckedRows.c01192)⟩
def g176 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,79,(span_leaf SevenPrefixBounds.e01193 SevenCheckedRows.c01193)⟩
def g177 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,83,(span_leaf SevenPrefixBounds.e01194 SevenCheckedRows.c01194)⟩
def g178 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,89,(span_leaf SevenPrefixBounds.e01195 SevenCheckedRows.c01195)⟩
def g179 : GroupCertificate SevenInterval.checked :=
  ⟨5,43,97,(span_leaf SevenPrefixBounds.e01196 (by rfl))⟩
def g180 : GroupCertificate SevenInterval.checked :=
  ⟨5,47,53,(span_leaf SevenPrefixBounds.e01197 SevenCheckedRows.c01197)⟩
def g181 : GroupCertificate SevenInterval.checked :=
  ⟨5,47,59,(span_leaf SevenPrefixBounds.e01198 SevenCheckedRows.c01198)⟩
def g182 : GroupCertificate SevenInterval.checked :=
  ⟨5,47,67,(span_leaf SevenPrefixBounds.e01199 SevenCheckedRows.c01199)⟩
def g183 : GroupCertificate SevenInterval.checked :=
  ⟨5,47,73,(span_leaf SevenPrefixBounds.e01200 SevenCheckedRows.c01200)⟩
def g184 : GroupCertificate SevenInterval.checked :=
  ⟨5,47,79,(span_leaf SevenPrefixBounds.e01201 SevenCheckedRows.c01201)⟩
def g185 : GroupCertificate SevenInterval.checked :=
  ⟨5,47,83,(span_leaf SevenPrefixBounds.e01202 SevenCheckedRows.c01202)⟩
def g186 : GroupCertificate SevenInterval.checked :=
  ⟨5,47,89,(span_leaf SevenPrefixBounds.e01203 (by rfl))⟩
def g187 : GroupCertificate SevenInterval.checked :=
  ⟨5,53,59,(span_leaf SevenPrefixBounds.e01204 SevenCheckedRows.c01204)⟩
def g188 : GroupCertificate SevenInterval.checked :=
  ⟨5,53,67,(span_leaf SevenPrefixBounds.e01205 SevenCheckedRows.c01205)⟩
def g189 : GroupCertificate SevenInterval.checked :=
  ⟨5,53,73,(span_leaf SevenPrefixBounds.e01206 SevenCheckedRows.c01206)⟩
def g190 : GroupCertificate SevenInterval.checked :=
  ⟨5,53,79,(span_leaf SevenPrefixBounds.e01207 SevenCheckedRows.c01207)⟩
def g191 : GroupCertificate SevenInterval.checked :=
  ⟨5,53,83,(span_leaf SevenPrefixBounds.e01208 SevenCheckedRows.c01208)⟩
def g192 : GroupCertificate SevenInterval.checked :=
  ⟨5,59,67,(span_leaf SevenPrefixBounds.e01209 SevenCheckedRows.c01209)⟩
def g193 : GroupCertificate SevenInterval.checked :=
  ⟨5,59,73,(span_leaf SevenPrefixBounds.e01210 SevenCheckedRows.c01210)⟩
def g194 : GroupCertificate SevenInterval.checked :=
  ⟨5,59,79,(span_leaf SevenPrefixBounds.e01211 SevenCheckedRows.c01211)⟩
def g195 : GroupCertificate SevenInterval.checked :=
  ⟨5,59,83,(span_leaf SevenPrefixBounds.e01212 (by rfl))⟩
def g196 : GroupCertificate SevenInterval.checked :=
  ⟨5,67,73,(span_leaf SevenPrefixBounds.e01213 SevenCheckedRows.c01213)⟩
def g197 : GroupCertificate SevenInterval.checked :=
  ⟨5,67,79,(span_leaf SevenPrefixBounds.e01214 (by rfl))⟩
def g198 : GroupCertificate SevenInterval.checked :=
  ⟨5,73,79,(span_leaf SevenPrefixBounds.e01215 (by rfl))⟩
def g199 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,31,(span_join (span_leaf SevenPrefixBounds.e01216 SevenCheckedRows.c01216) (span_leaf SevenPrefixBounds.e01217 SevenCheckedRows.c01217))⟩
def g200 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,37,(span_leaf SevenPrefixBounds.e01218 SevenCheckedRows.c01218)⟩
def g201 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,41,(span_leaf SevenPrefixBounds.e01219 SevenCheckedRows.c01219)⟩
def g202 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,47,(span_leaf SevenPrefixBounds.e01220 SevenCheckedRows.c01220)⟩
def g203 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,53,(span_leaf SevenPrefixBounds.e01221 SevenCheckedRows.c01221)⟩
def g204 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,59,(span_leaf SevenPrefixBounds.e01222 SevenCheckedRows.c01222)⟩
def g205 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,61,(span_leaf SevenPrefixBounds.e01223 SevenCheckedRows.c01223)⟩
def g206 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,73,(span_leaf SevenPrefixBounds.e01224 SevenCheckedRows.c01224)⟩
def g207 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,79,(span_leaf SevenPrefixBounds.e01225 SevenCheckedRows.c01225)⟩
def g208 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,83,(span_leaf SevenPrefixBounds.e01226 SevenCheckedRows.c01226)⟩
def g209 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,97,(span_leaf SevenPrefixBounds.e01227 SevenCheckedRows.c01227)⟩
def g210 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,101,(span_leaf SevenPrefixBounds.e01228 SevenCheckedRows.c01228)⟩
def g211 : GroupCertificate SevenInterval.checked :=
  ⟨7,11,103,(span_leaf SevenPrefixBounds.e01229 (by rfl))⟩
def g212 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,23,(span_leaf SevenPrefixBounds.e01230 SevenCheckedRows.c01230)⟩
def g213 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,31,(span_leaf SevenPrefixBounds.e01231 SevenCheckedRows.c01231)⟩
def g214 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,37,(span_leaf SevenPrefixBounds.e01232 SevenCheckedRows.c01232)⟩
def g215 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,41,(span_leaf SevenPrefixBounds.e01233 SevenCheckedRows.c01233)⟩
def g216 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,47,(span_leaf SevenPrefixBounds.e01234 SevenCheckedRows.c01234)⟩
def g217 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,59,(span_leaf SevenPrefixBounds.e01235 SevenCheckedRows.c01235)⟩
def g218 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,61,(span_leaf SevenPrefixBounds.e01236 SevenCheckedRows.c01236)⟩
def g219 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,67,(span_leaf SevenPrefixBounds.e01237 SevenCheckedRows.c01237)⟩
def g220 : GroupCertificate SevenInterval.checked :=
  ⟨7,13,73,(span_leaf SevenPrefixBounds.e01238 (by rfl))⟩
def g221 : GroupCertificate SevenInterval.checked :=
  ⟨7,17,19,(span_leaf SevenPrefixBounds.e01239 SevenCheckedRows.c01239)⟩
def g222 : GroupCertificate SevenInterval.checked :=
  ⟨7,17,23,(span_leaf SevenPrefixBounds.e01240 SevenCheckedRows.c01240)⟩
def g223 : GroupCertificate SevenInterval.checked :=
  ⟨7,17,31,(span_leaf SevenPrefixBounds.e01241 SevenCheckedRows.c01241)⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def g224 : GroupCertificate SevenInterval.checked :=
  ⟨7,17,37,(span_leaf SevenPrefixBounds.e01242 SevenCheckedRows.c01242)⟩
def g225 : GroupCertificate SevenInterval.checked :=
  ⟨7,17,41,(span_leaf SevenPrefixBounds.e01243 SevenCheckedRows.c01243)⟩
def g226 : GroupCertificate SevenInterval.checked :=
  ⟨7,17,47,(span_leaf SevenPrefixBounds.e01244 SevenCheckedRows.c01244)⟩
def g227 : GroupCertificate SevenInterval.checked :=
  ⟨7,17,53,(span_leaf SevenPrefixBounds.e01245 (by rfl))⟩
def g228 : GroupCertificate SevenInterval.checked :=
  ⟨7,19,23,(span_leaf SevenPrefixBounds.e01246 SevenCheckedRows.c01246)⟩
def g229 : GroupCertificate SevenInterval.checked :=
  ⟨7,19,31,(span_leaf SevenPrefixBounds.e01247 SevenCheckedRows.c01247)⟩
def g230 : GroupCertificate SevenInterval.checked :=
  ⟨7,19,37,(span_leaf SevenPrefixBounds.e01248 SevenCheckedRows.c01248)⟩
def g231 : GroupCertificate SevenInterval.checked :=
  ⟨7,19,41,(span_leaf SevenPrefixBounds.e01249 SevenCheckedRows.c01249)⟩
def g232 : GroupCertificate SevenInterval.checked :=
  ⟨7,19,47,(span_leaf SevenPrefixBounds.e01250 (by rfl))⟩
def g233 : GroupCertificate SevenInterval.checked :=
  ⟨7,23,31,(span_leaf SevenPrefixBounds.e01251 SevenCheckedRows.c01251)⟩
def g234 : GroupCertificate SevenInterval.checked :=
  ⟨7,23,37,(span_leaf SevenPrefixBounds.e01252 SevenCheckedRows.c01252)⟩
def g235 : GroupCertificate SevenInterval.checked :=
  ⟨7,23,41,(span_leaf SevenPrefixBounds.e01253 (by rfl))⟩
def g236 : GroupCertificate SevenInterval.checked :=
  ⟨7,31,37,(span_leaf SevenPrefixBounds.e01254 SevenCheckedRows.c01254)⟩
def g237 : GroupCertificate SevenInterval.checked :=
  ⟨11,13,17,(span_leaf SevenPrefixBounds.e01255 SevenCheckedRows.c01255)⟩
def g238 : GroupCertificate SevenInterval.checked :=
  ⟨11,13,19,(span_leaf SevenPrefixBounds.e01256 SevenCheckedRows.c01256)⟩
def g239 : GroupCertificate SevenInterval.checked :=
  ⟨11,13,29,(span_leaf SevenPrefixBounds.e01257 SevenCheckedRows.c01257)⟩
def g240 : GroupCertificate SevenInterval.checked :=
  ⟨11,13,31,(span_leaf SevenPrefixBounds.e01258 SevenCheckedRows.c01258)⟩
def g241 : GroupCertificate SevenInterval.checked :=
  ⟨11,17,19,(span_leaf SevenPrefixBounds.e01259 SevenCheckedRows.c01259)⟩
def g242 : GroupCertificate SevenInterval.checked :=
  ⟨11,17,29,(span_leaf SevenPrefixBounds.e01260 SevenCheckedRows.c01260)⟩
def g243 : GroupCertificate SevenInterval.checked :=
  ⟨11,19,29,(span_leaf SevenPrefixBounds.e01261 (by rfl))⟩
def g244 : GroupCertificate SevenInterval.checked :=
  ⟨13,17,19,(span_leaf SevenPrefixBounds.e01262 SevenCheckedRows.c01262)⟩
def g245 : GroupCertificate SevenInterval.checked :=
  ⟨13,17,23,(span_leaf SevenPrefixBounds.e01263 SevenCheckedRows.c01263)⟩
def g246 : GroupCertificate SevenInterval.checked :=
  ⟨13,19,23,(span_leaf SevenPrefixBounds.e01264 (by rfl))⟩
def g247 : GroupCertificate SevenInterval.checked :=
  ⟨17,19,23,(span_leaf SevenPrefixBounds.e01265 (by rfl))⟩

end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

open SevenPrefixGroups

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def certifiedGroups : List (GroupCertificate SevenInterval.checked) :=
  [g000,g001,g002,g003,g004,g005,g006,g007,g008,g009,g010,g011,g012,g013,g014,g015,g016,g017,g018,g019,g020,g021,g022,g023,g024,g025,g026,g027,g028,g029,g030,g031,g032,g033,g034,g035,g036,g037,g038,g039,g040,g041,g042,g043,g044,g045,g046,g047,g048,g049,g050,g051,g052,g053,g054,g055,g056,g057,g058,g059,g060,g061,g062,g063,g064,g065,g066,g067,g068,g069,g070,g071,g072,g073,g074,g075,g076,g077,g078,g079,g080,g081,g082,g083,g084,g085,g086,g087,g088,g089,g090,g091,g092,g093,g094,g095,g096,g097,g098,g099,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120,g121,g122,g123,g124,g125,g126,g127,g128,g129,g130,g131,g132,g133,g134,g135,g136,g137,g138,g139,g140,g141,g142,g143,g144,g145,g146,g147,g148,g149,g150,g151,g152,g153,g154,g155,g156,g157,g158,g159,g160,g161,g162,g163,g164,g165,g166,g167,g168,g169,g170,g171,g172,g173,g174,g175,g176,g177,g178,g179,g180,g181,g182,g183,g184,g185,g186,g187,g188,g189,g190,g191,g192,g193,g194,g195,g196,g197,g198,g199,g200,g201,g202,g203,g204,g205,g206,g207,g208,g209,g210,g211,g212,g213,g214,g215,g216,g217,g218,g219,g220,g221,g222,g223,g224,g225,g226,g227,g228,g229,g230,g231,g232,g233,g234,g235,g236,g237,g238,g239,g240,g241,g242,g243,g244,g245,g246,g247]

private theorem group_keys : groupKeys = certifiedGroups.map GroupCertificate.key := by
  rw [SevenPrefixKeys.keys_eq]
  rfl

theorem checked_of_mem (b c d e : ℕ) (h : (b,c,d,e) ∈ SevenPrefixes.prefixes) :
    SevenInterval.checked b c d e = true :=
  all_of_group_certificates certifiedGroups group_keys h


end OddPerfectResearch.PrimitiveRadical.SevenPrefixAssembly

namespace OddPerfectResearch.PrimitiveRadical

private theorem seven_all_prefixes : SevenEliminator :=
  seven_eliminator_of_coverage SevenPrefixAssembly.checked_of_mem

/-- The radical bound for every primitive nondeficient positive integer
with exactly seven distinct prime factors. -/
theorem seven_prime_case (n : ℕ) (hn : 0<n) (hcard : n.primeFactors.card = 7)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id :=
  seven_prime_case_of_eliminator seven_all_prefixes n hn hcard hnd hprimitive

/-- The radical bound for every primitive nondeficient positive integer
with at most seven distinct prime factors. -/
theorem at_most_seven_prime_case (n : ℕ) (hn : 0<n) (hcard : n.primeFactors.card ≤ 7)
    (hnd : 2*n ≤ n.divisors.sum id)
    (hprimitive : ∀ d : ℕ, d ∣ n → d<n → d.divisors.sum id < 2*d) :
    ∃ p ∈ n.primeFactors, p^(n.factorization p+1) < 2*n.primeFactors.prod id :=
  at_most_seven_prime_case_of_eliminator seven_all_prefixes n hn hcard hnd hprimitive

end OddPerfectResearch.PrimitiveRadical
