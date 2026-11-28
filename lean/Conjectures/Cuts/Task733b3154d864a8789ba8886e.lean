import Mathlib

namespace Goldbach1b34Proof

namespace GoldbachPolyDiff

open Finset Polynomial
open scoped BigOperators

noncomputable def differencePolynomial (P : Polynomial ℤ) (h u : ℤ) : Polynomial ℤ :=
  P.taylor h - P - Polynomial.C u

theorem differencePolynomial_ne_zero (P : Polynomial ℤ) (h u : ℤ)
    (hdegree : 2 ≤ P.natDegree) (hh : h ≠ 0) :
    differencePolynomial P h u ≠ 0 := by
  let k := P.natDegree - 1
  let H := P.hasseDeriv k
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have h1k : 1 + k = P.natDegree := by dsimp [k]; omega
  have hHdeg : H.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_hasseDeriv_le P k).trans
    dsimp [k]
    omega
  have hH_eval : H.eval h = H.coeff 1 * h + H.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hHdeg]
    simp
  have hP0 : P ≠ 0 := by
    intro he
    simp [he] at hdegree
  have hH1 : H.coeff 1 ≠ 0 := by
    change (P.hasseDeriv k).coeff 1 ≠ 0
    rw [Polynomial.hasseDeriv_coeff, h1k, Polynomial.coeff_natDegree]
    apply mul_ne_zero
    · exact_mod_cast (Nat.choose_pos (show k ≤ P.natDegree by dsimp [k]; omega)).ne'
    · exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hH0 : H.coeff 0 = P.coeff k := by
    change (P.hasseDeriv k).coeff 0 = P.coeff k
    rw [Polynomial.hasseDeriv_coeff]
    simp
  have hC : ((Polynomial.C u).coeff k) = 0 := by
    exact Polynomial.coeff_C_of_ne_zero hk0
  have hq : (differencePolynomial P h u).coeff k = H.coeff 1 * h := by
    simp only [differencePolynomial, Polynomial.coeff_sub, Polynomial.taylor_coeff, hC]
    change H.eval h - P.coeff k - 0 = H.coeff 1 * h
    rw [hH_eval, hH0]
    ring
  intro he
  rw [he, Polynomial.coeff_zero] at hq
  exact (mul_ne_zero hH1 hh) hq.symm

theorem differencePolynomial_natDegree_le (P : Polynomial ℤ) (h u : ℤ) :
    (differencePolynomial P h u).natDegree ≤ P.natDegree := by
  unfold differencePolynomial
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp

theorem differencePolynomial_eval (P : Polynomial ℤ) (h u x : ℤ) :
    (differencePolynomial P h u).eval x = P.eval (x+h) - P.eval x - u := by
  simp [differencePolynomial, Polynomial.taylor_apply, Polynomial.eval_comp]

def differencePairs (P : Polynomial ℤ) (A : Finset ℤ) (u : ℤ) : Finset (ℤ × ℤ) :=
  (A.product A).filter fun v => P.eval v.2 - P.eval v.1 = u

private def signedDivisors (u : ℤ) : Finset ℤ :=
  (u.natAbs.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (u.natAbs.divisors.image fun d : ℕ => -(d : ℤ))

private theorem signedDivisors_card (u : ℤ) :
    (signedDivisors u).card ≤ 2 * u.natAbs.divisors.card := by
  unfold signedDivisors
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem signedDivisors_mem {u h : ℤ} (hu : u ≠ 0) (hd : h ∣ u) :
    h ∈ signedDivisors u := by
  have habs : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu
  have hh : h.natAbs ∈ u.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, habs⟩
  unfold signedDivisors
  by_cases hn : 0 ≤ h
  · exact mem_union_left _ (mem_image.mpr ⟨h.natAbs, hh, Int.natAbs_of_nonneg hn⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨h.natAbs, hh,
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)).symm⟩)

private theorem signedDivisors_ne_zero {u h : ℤ} (hh : h ∈ signedDivisors u) : h ≠ 0 := by
  have hpos {n : ℕ} (hn : n ∈ u.natAbs.divisors) : 0 < n := Nat.pos_of_mem_divisors hn
  unfold signedDivisors at hh
  rcases mem_union.mp hh with hh | hh
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact Int.ofNat_ne_zero.mpr (hpos hn).ne'
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (hpos hn).ne')

theorem differencePairs_card_le (P : Polynomial ℤ) (A : Finset ℤ) (u : ℤ)
    (hdegree : 2 ≤ P.natDegree) (hu : u ≠ 0) :
    (differencePairs P A u).card ≤ 2 * P.natDegree * u.natAbs.divisors.card := by
  classical
  let B := signedDivisors u
  let R (h : ℤ) := (differencePolynomial P h u).roots.toFinset
  let f (x : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨x.2-x.1, x.1⟩
  have hmaps (x : ℤ × ℤ) (hx : x ∈ differencePairs P A u) : f x ∈ B.sigma R := by
    rcases x with ⟨b,d⟩
    have hd := (mem_filter.mp hx).2
    change P.eval d - P.eval b = u at hd
    have hdvd : d-b ∣ u := hd ▸ Polynomial.sub_dvd_eval_sub d b P
    have hmem : d-b ∈ B := signedDivisors_mem hu hdvd
    have hne := differencePolynomial_ne_zero P (d-b) u hdegree (signedDivisors_ne_zero hmem)
    apply Finset.mem_sigma.mpr
    refine ⟨hmem, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)⟩
    change (differencePolynomial P (d-b) u).eval b = 0
    rw [differencePolynomial_eval, show b+(d-b)=d by omega, hd, sub_self]
  have hf : Set.InjOn f (↑(differencePairs P A u) : Set (ℤ × ℤ)) := by
    intro x _ y _ h
    have h1 := congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h
    have h2 := congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h
    change x.1 = y.1 at h1
    change x.2-x.1 = y.2-y.1 at h2
    exact Prod.ext h1 (by omega)
  calc
    _ ≤ (B.sigma R).card := Finset.card_le_card_of_injOn f hmaps hf
    _ = ∑ h ∈ B, (R h).card := Finset.card_sigma _ _
    _ ≤ ∑ _h ∈ B, P.natDegree := by
      apply Finset.sum_le_sum
      intro h _
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (differencePolynomial_natDegree_le P h u))
    _ = B.card * P.natDegree := by simp
    _ ≤ (2*u.natAbs.divisors.card) * P.natDegree :=
      Nat.mul_le_mul_right _ (signedDivisors_card u)
    _ = _ := by ring

theorem evalFiber_card_le (P : Polynomial ℤ) (A : Finset ℤ) (v : ℤ)
    (hdegree : 0 < P.natDegree) :
    (A.filter fun x => P.eval x = v).card ≤ P.natDegree := by
  let Q := P - Polynomial.C v
  have hn : Q ≠ 0 := by
    intro h
    have he : P = Polynomial.C v := sub_eq_zero.mp h
    rw [he, Polynomial.natDegree_C] at hdegree
    exact (lt_irrefl _ hdegree)
  have hQdeg : Q.natDegree ≤ P.natDegree := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hsub : (A.filter fun x => P.eval x = v) ⊆ Q.roots.toFinset := by
    intro x hx
    have hxv := (Finset.mem_filter.mp hx).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change (P - Polynomial.C v).eval x = 0
    simp [hxv]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hQdeg))

end GoldbachPolyDiff

namespace GoldbachPolyDiv

open Finset Filter Topology
open scoped BigOperators

private theorem divisorPower (K : ℕ) (_hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ K ≤ C * n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hl
  let c : ℝ := (2 : ℝ) ^ K * ((E : ℝ) + 1) ^ K
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E]))
  have small (e : ℕ) : ((e : ℝ) + 1) ^ K ≤ c * (2 : ℝ) ^ e := by
    by_cases h : e ≤ E
    · calc
        ((e : ℝ) + 1) ^ K ≤ ((E : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right h 1) K
        _ ≤ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ c * (2 : ℝ) ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    · have he := hE e (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
      have h2e : (e : ℝ) + 1 ≤ 2 * (e : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ K :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
      calc
        ((e : ℝ) + 1) ^ K ≤ (2 * (e : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) h2e K
        _ = (2 : ℝ) ^ K * (e : ℝ) ^ K := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ c * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hE1) (by positivity)
  let P : ℕ := 2 ^ K
  refine ⟨c ^ P, one_le_pow₀ hc, ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = n := by
    exact_mod_cast (by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ^ K ≤ (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        intro e
        induction e with
        | zero => norm_num
        | succ e ih =>
          push_cast
          rw [pow_succ]
          linarith [show (0 : ℝ) ≤ e by positivity]
      calc
        _ ≤ ((2 : ℝ) ^ n.factorization p) ^ K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2 : ℝ) ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 ^ K ≤ p by omega)) _
  have hcount : ((n.primeFactors.filter (· < P)).card) ≤ P := by
    have : n.primeFactors.filter (· < P) ⊆ range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p < P then c else 1) ≤ c ^ P := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hKpos : 0 < K := by
    by_contra! h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hK_le : (1 : ℝ) / (K : ℝ) ≤ δ := by
    have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
    have h1 : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    exact (div_le_iff₀ hKR).mpr (by linarith)
  obtain ⟨C, hC1, hpow⟩ := divisorPower K hKpos
  let p : ℝ := 1 / (K : ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC0 : 0 ≤ C := hCpos.le
  refine ⟨C ^ p, Real.rpow_pos_of_pos hCpos p, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) K)
    (hpow m hm) hp0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
    Real.mul_rpow hC0 (Nat.cast_nonneg m)] at h1
  have hKp : (K : ℝ) * p = 1 := by dsimp [p]; field_simp [hKR]
  rw [hKp, Real.rpow_one] at h1
  have hm_exp : (m : ℝ) ^ p ≤ (m : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hm1 hK_le
  exact h1.trans (mul_le_mul_of_nonneg_left hm_exp (Real.rpow_nonneg hC0 p))

end GoldbachPolyDiv

open Finset Polynomial
open scoped BigOperators

private def liftSupport (A : Finset ℕ) : Finset ℤ :=
  A.map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

private theorem mem_liftSupport {A : Finset ℕ} {z : ℤ} :
    z ∈ liftSupport A ↔ ∃ a ∈ A, (a : ℤ) = z :=
  mem_map

private theorem liftSupport_eval_le (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) :
    ∀ x ∈ liftSupport A, |((P.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_liftSupport.mp hx
  have haM : a ≤ M := (Finset.mem_Icc.mp (hA ha)).2
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast haM
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  calc
    |∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * (a : ℝ) ^ i|
      ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ) * (a : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| * (M : ℝ) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) ^ i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg a) haR i).trans
          (pow_le_pow_right₀ hMR (by simpa using mem_range.mp hi))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

private theorem diffPairs_eps_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ∀ ℓ : ℤ, ℓ ≠ 0 →
        |(ℓ : ℝ)| ≤ 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree →
        ((GoldbachPolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  have hDpos : 0 < P.natDegree := by omega
  have hDR : 0 < (P.natDegree : ℝ) := by exact_mod_cast hDpos
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 < δ := div_pos hε hDR
  obtain ⟨Cd, hCd, hdiv⟩ := GoldbachPolyDiv.divisor_bound hδ
  let Kcoef : ℝ := 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  have hKpos : 1 ≤ Kcoef := by
    dsimp [Kcoef]
    have : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let C : ℝ := 2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun M hM A hA ℓ hℓ0 hℓbd => ?_⟩
  have hcard := GoldbachPolyDiff.differencePairs_card_le P (liftSupport A) ℓ hdeg hℓ0
  have hcardR : ((GoldbachPolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ) ≤
      2 * (P.natDegree : ℝ) * (ℓ.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
  have hpos : 0 < ℓ.natAbs := Int.natAbs_pos.mpr hℓ0
  have hdb := hdiv ℓ.natAbs hpos
  have hℓnat : (ℓ.natAbs : ℝ) ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
    have hnatR : (ℓ.natAbs : ℝ) = |(ℓ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs ℓ]; rfl
    rw [hnatR]; exact hℓbd
  have hexp := Real.rpow_le_rpow (Nat.cast_nonneg _) hℓnat hδ.le
  have hpowM : ((M : ℝ) ^ P.natDegree) ^ δ = (M : ℝ) ^ ε := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1; dsimp [δ]; field_simp
  have hmul : (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by
    calc
      (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (ℓ.natAbs : ℝ) ^ δ := hdb
      _ ≤ Cd * (Kcoef * (M : ℝ) ^ P.natDegree) ^ δ := mul_le_mul_of_nonneg_left hexp hCd.le
      _ = Cd * (Kcoef ^ δ * ((M : ℝ) ^ P.natDegree) ^ δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by rw [hpowM]
  calc
    ((GoldbachPolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ)
      ≤ 2 * (P.natDegree : ℝ) * (ℓ.natAbs.divisors.card : ℝ) := hcardR
    _ ≤ 2 * (P.natDegree : ℝ) * (Cd * (Kcoef ^ δ * (M : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = C * (M : ℝ) ^ ε := by dsimp [C]; ring

private noncomputable def evalFiberFin (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ) : Finset ℕ :=
  A.filter fun a => P.eval (a : ℤ) = v

private theorem evalFiberFin_card_le (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ)
    (hdeg : 0 < P.natDegree) :
    (evalFiberFin P A v).card ≤ P.natDegree := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hcard : (evalFiberFin P A v).card = ((evalFiberFin P A v).map f).card :=
    (Finset.card_map f).symm
  have hsub : (evalFiberFin P A v).map f ⊆ (liftSupport A).filter fun z => P.eval z = v := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_liftSupport.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  rw [hcard]
  exact (Finset.card_le_card hsub).trans (GoldbachPolyDiff.evalFiber_card_le P (liftSupport A) v hdeg)

private theorem nat_abs_add_sub_six_le (M : ℕ) (hM : 1 ≤ M) (P : Polynomial ℤ)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M)
    {a1 a2 a3 a4 a5 a6 : ℕ}
    (h1 : a1 ∈ A) (h2 : a2 ∈ A) (h3 : a3 ∈ A) (h4 : a4 ∈ A) (h5 : a5 ∈ A) (h6 : a6 ∈ A)
    (s1 s2 s3 s4 s5 s6 : ℤ)
    (hs1 : |s1| ≤ 1) (hs2 : |s2| ≤ 1) (hs3 : |s3| ≤ 1)
    (hs4 : |s4| ≤ 1) (hs5 : |s5| ≤ 1) (hs6 : |s6| ≤ 1) :
    |((s1 * P.eval (a1 : ℤ) + s2 * P.eval (a2 : ℤ) + s3 * P.eval (a3 : ℤ) +
        s4 * P.eval (a4 : ℤ) + s5 * P.eval (a5 : ℤ) + s6 * P.eval (a6 : ℤ) : ℤ) : ℝ)| ≤
      6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
  let K : ℝ := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ P.natDegree := by positivity
  let ev : ℕ → ℤ := fun a => P.eval (a : ℤ)
  have hb (a : ℕ) (ha : a ∈ A) (s : ℤ) (hs : |s| ≤ 1) :
      |(s : ℝ) * (ev a : ℝ)| ≤ (1 + K) * (M : ℝ) ^ P.natDegree := by
    have hP := liftSupport_eval_le P M hM A hA (a : ℤ) (mem_liftSupport.mpr ⟨a, ha, rfl⟩)
    have hsR : |(s : ℝ)| ≤ 1 := by exact_mod_cast hs
    rw [abs_mul]
    calc
      |(s : ℝ)| * |(ev a : ℝ)|
        ≤ 1 * (K * (M : ℝ) ^ P.natDegree) := mul_le_mul hsR hP (abs_nonneg _) zero_le_one
      _ = K * (M : ℝ) ^ P.natDegree := one_mul _
      _ ≤ (1 + K) * (M : ℝ) ^ P.natDegree :=
          mul_le_mul_of_nonneg_right (by linarith) hM0
  have h1' := hb a1 h1 s1 hs1
  have h2' := hb a2 h2 s2 hs2
  have h3' := hb a3 h3 s3 hs3
  have h4' := hb a4 h4 s4 hs4
  have h5' := hb a5 h5 s5 hs5
  have h6' := hb a6 h6 s6 hs6
  change |((s1 * ev a1 + s2 * ev a2 + s3 * ev a3 +
      s4 * ev a4 + s5 * ev a5 + s6 * ev a6 : ℤ) : ℝ)| ≤ _
  push_cast
  calc
    |(s1 : ℝ) * (ev a1 : ℝ) + (s2 : ℝ) * (ev a2 : ℝ) +
        (s3 : ℝ) * (ev a3 : ℝ) + (s4 : ℝ) * (ev a4 : ℝ) +
        (s5 : ℝ) * (ev a5 : ℝ) + (s6 : ℝ) * (ev a6 : ℝ)|
      ≤ |(s1 : ℝ) * (ev a1 : ℝ)| + |(s2 : ℝ) * (ev a2 : ℝ)| +
          |(s3 : ℝ) * (ev a3 : ℝ)| + |(s4 : ℝ) * (ev a4 : ℝ)| +
          |(s5 : ℝ) * (ev a5 : ℝ)| + |(s6 : ℝ) * (ev a6 : ℝ)| := by
        linarith [abs_add_le ((s1 : ℝ) * (ev a1 : ℝ) + (s2 : ℝ) * (ev a2 : ℝ) +
            (s3 : ℝ) * (ev a3 : ℝ) + (s4 : ℝ) * (ev a4 : ℝ) +
            (s5 : ℝ) * (ev a5 : ℝ)) ((s6 : ℝ) * (ev a6 : ℝ)),
          abs_add_le ((s1 : ℝ) * (ev a1 : ℝ) + (s2 : ℝ) * (ev a2 : ℝ) +
            (s3 : ℝ) * (ev a3 : ℝ) + (s4 : ℝ) * (ev a4 : ℝ))
            ((s5 : ℝ) * (ev a5 : ℝ)),
          abs_add_le ((s1 : ℝ) * (ev a1 : ℝ) + (s2 : ℝ) * (ev a2 : ℝ) +
            (s3 : ℝ) * (ev a3 : ℝ)) ((s4 : ℝ) * (ev a4 : ℝ)),
          abs_add_le ((s1 : ℝ) * (ev a1 : ℝ) + (s2 : ℝ) * (ev a2 : ℝ))
            ((s3 : ℝ) * (ev a3 : ℝ)),
          abs_add_le ((s1 : ℝ) * (ev a1 : ℝ)) ((s2 : ℝ) * (ev a2 : ℝ))]
    _ ≤ (1 + K) * (M : ℝ) ^ P.natDegree * 6 := by linarith
    _ = 6 * (1 + K) * (M : ℝ) ^ P.natDegree := by ring

private def otherFin3 (i : Fin 3) : Fin 3 × Fin 3 :=
  if i = 0 then (1, 2) else if i = 1 then (0, 2) else (0, 1)

private theorem sum_fin3_pivot (i : Fin 3) (f : Fin 3 → ℤ) :
    ∑ j : Fin 3, f j = f i + f (otherFin3 i).1 + f (otherFin3 i).2 := by
  fin_cases i <;> simp [otherFin3, Fin.sum_univ_three] <;> ring

private theorem tuple3_eq_of_pivot (i : Fin 3) (u v : Fin 3 → ℕ)
    (h1 : u i = v i) (h2 : u (otherFin3 i).1 = v (otherFin3 i).1)
    (h3 : u (otherFin3 i).2 = v (otherFin3 i).2) : u = v := by
  funext x
  fin_cases i <;> fin_cases x <;> simp_all [otherFin3]

private def remFin3 (p : Fin 3 × Fin 3) : Fin 3 :=
  if p.1 ≠ 0 ∧ p.2 ≠ 0 then 0 else if p.1 ≠ 1 ∧ p.2 ≠ 1 then 1 else 2

private theorem sum_fin3_pair (p : Fin 3 × Fin 3) (hp : p.1 < p.2) (f : Fin 3 → ℤ) :
    ∑ j : Fin 3, f j = f p.1 + f p.2 + f (remFin3 p) := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp_all [remFin3, Fin.sum_univ_three] <;> ring

private theorem tuple3_eq_of_pair (p : Fin 3 × Fin 3) (hp : p.1 < p.2) (u v : Fin 3 → ℕ)
    (h1 : u p.1 = v p.1) (h2 : u p.2 = v p.2) (h3 : u (remFin3 p) = v (remFin3 p)) : u = v := by
  funext x
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all [remFin3]

private theorem exists_dup_fin3 {x : Fin 3 → ℕ} (hx : ¬Function.Injective x) :
    ∃ p : Fin 3 × Fin 3, p.1 < p.2 ∧ x p.1 = x p.2 := by
  by_contra h
  push Not at h
  apply hx
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h (i, j) hlt)
  · rfl
  · exact absurd hij.symm (h (j, i) hgt)

private theorem card_triple_shared (P : Polynomial ℤ) (hdeg : 4 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        (∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨Cd, hCd, hdiff⟩ := diffPairs_eps_bound P (by omega) ε hε
  let D : ℝ := (P.natDegree : ℝ)
  let C : ℝ := 9 * (Cd + D ^ 2)
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast (by omega : 0 < P.natDegree)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, fun M hM A hA => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) hε.le
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    (∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2))
  let pairs : Finset (Fin 3 × Fin 3) := univ
  let slice (q : Fin 3 × Fin 3) := S.filter fun z => z.1 q.1 = z.2 q.2
  have hSsub : S ⊆ pairs.biUnion slice := by
    intro z hz
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hz).2.2
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hz, hq⟩⟩
  have hslice_le (q : Fin 3 × Fin 3) :
      ((slice q).card : ℝ) ≤ (Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    let p1 := otherFin3 q.1
    let p2 := otherFin3 q.2
    let f1 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℕ × ℕ × ℕ := (z.1 q.1, z.1 p1.2, z.2 p2.2)
    let f2 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℕ × ℕ × ℕ := (z.1 q.1, z.1 p1.2, z.2 p2.1)
    let ell (w : ℕ × ℕ × ℕ) : ℤ := P.eval (w.2.2 : ℤ) - P.eval (w.2.1 : ℤ)
    let A3 := A ×ˢ A ×ˢ A
    let S1 := (slice q).filter fun z => ell (f1 z) ≠ 0
    let S2 := (slice q).filter fun z => ell (f1 z) = 0
    have hsplit : slice q = S1 ∪ S2 := by
      ext z; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
    have hS1_le : (S1.card : ℝ) ≤ Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      let A3nz := A3.filter fun w => ell w ≠ 0
      let g1 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Σ _ : ℕ × ℕ × ℕ, ℤ × ℤ :=
        ⟨f1 z, ((z.2 p2.1 : ℤ), (z.1 p1.1 : ℤ))⟩
      let B1 := A3nz.sigma fun w => GoldbachPolyDiff.differencePairs P (liftSupport A) (ell w)
      have hmaps : ∀ z ∈ S1, g1 z ∈ B1 := by
        intro z hz
        have hzs := (Finset.mem_filter.mp hz).1
        have hℓ0 : ell (f1 z) ≠ 0 := (Finset.mem_filter.mp hz).2
        have hzS := (Finset.mem_filter.mp hzs).1
        have hqeq : z.1 q.1 = z.2 q.2 := (Finset.mem_filter.mp hzs).2
        have hzTT := (Finset.mem_filter.mp hzS).1
        have hsum := (Finset.mem_filter.mp hzS).2.1
        have hxA : ∀ j, z.1 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
        have hyA : ∀ j, z.2 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA q.1, Finset.mem_product.mpr ⟨hxA p1.2, hyA p2.2⟩⟩, hℓ0⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_liftSupport.mpr ⟨z.2 p2.1, hyA p2.1, rfl⟩,
            mem_liftSupport.mpr ⟨z.1 p1.1, hxA p1.1, rfl⟩⟩, ?_⟩
        have hL := sum_fin3_pivot q.1 (fun j => P.eval (z.1 j : ℤ))
        have hR := sum_fin3_pivot q.2 (fun j => P.eval (z.2 j : ℤ))
        dsimp [g1, ell, f1, p1, p2]
        rw [hL, hR] at hsum
        rw [hqeq] at hsum
        linarith
      have hinj : Set.InjOn g1 (↑S1 : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
        intro z₁ hz₁ z₂ hz₂ h
        have hq₁ : z₁.1 q.1 = z₁.2 q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2
        have hq₂ : z₂.1 q.1 = z₂.2 q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2
        have hf : f1 z₁ = f1 z₂ := congrArg Sigma.fst h
        have hs : (((z₁.2 p2.1 : ℤ), (z₁.1 p1.1 : ℤ)) : ℤ × ℤ) = ((z₂.2 p2.1 : ℤ), (z₂.1 p1.1 : ℤ)) := by
          exact eq_of_heq (Sigma.ext_iff.mp h).2
        have hxq : z₁.1 q.1 = z₂.1 q.1 := congrArg (fun t => t.1) hf
        have hxp12 : z₁.1 p1.2 = z₂.1 p1.2 := congrArg (fun t => t.2.1) hf
        have hyp22 : z₁.2 p2.2 = z₂.2 p2.2 := congrArg (fun t => t.2.2) hf
        have hyp21 : z₁.2 p2.1 = z₂.2 p2.1 := Int.ofNat.inj (congrArg Prod.fst hs)
        have hxp11 : z₁.1 p1.1 = z₂.1 p1.1 := Int.ofNat.inj (congrArg Prod.snd hs)
        exact Prod.ext
          (tuple3_eq_of_pivot q.1 z₁.1 z₂.1 hxq hxp11 hxp12)
          (tuple3_eq_of_pivot q.2 z₁.2 z₂.2 (by rw [← hq₁, ← hq₂, hxq]) hyp21 hyp22)
      have hcard_le : S1.card ≤ B1.card := Finset.card_le_card_of_injOn g1 hmaps hinj
      have hB1 : (B1.card : ℝ) ≤ Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        have hnat : B1.card = ∑ w ∈ A3nz, (GoldbachPolyDiff.differencePairs P (liftSupport A) (ell w)).card :=
          Finset.card_sigma _ _
        rw [hnat, Nat.cast_sum]
        calc
          ∑ w ∈ A3nz, ((GoldbachPolyDiff.differencePairs P (liftSupport A) (ell w)).card : ℝ)
            ≤ ∑ _w ∈ A3nz, Cd * (M : ℝ) ^ ε := by
              apply Finset.sum_le_sum
              intro w hw
              have hw3 := (Finset.mem_filter.mp hw).1
              have hℓ0 := (Finset.mem_filter.mp hw).2
              rcases Finset.mem_product.mp hw3 with ⟨hw1, hw2⟩
              rcases Finset.mem_product.mp hw2 with ⟨hw2, hw3'⟩
              have hbd := nat_abs_add_sub_six_le M hM1 P hA hw3' hw2 hw1 hw1 hw1 hw1
                1 (-1) 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              have hℓeq : ell w = 1 * P.eval (w.2.2 : ℤ) + (-1) * P.eval (w.2.1 : ℤ) +
                  0 * P.eval (w.1 : ℤ) + 0 * P.eval (w.1 : ℤ) + 0 * P.eval (w.1 : ℤ) + 0 * P.eval (w.1 : ℤ) := by
                dsimp [ell]; ring
              rw [hℓeq]
              exact hdiff M hM2 A hA _ (by rwa [← hℓeq]) (by simpa [hℓeq] using hbd)
          _ = (A3nz.card : ℝ) * (Cd * (M : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A3.card : ℝ) * (Cd * (M : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
          _ = Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
              dsimp [A3]; rw [Finset.card_product, Finset.card_product]; push_cast; ring
      exact (Nat.cast_le.mpr hcard_le).trans hB1
    have hS2_le : (S2.card : ℝ) ≤ D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      let g2 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Σ _ : ℕ × ℕ × ℕ, ℕ × ℕ :=
        ⟨f2 z, (z.1 p1.1, z.2 p2.2)⟩
      let B2 := A3.sigma fun w =>
        (evalFiberFin P A (P.eval (w.2.2 : ℤ))) ×ˢ (evalFiberFin P A (P.eval (w.2.1 : ℤ)))
      have hmaps : ∀ z ∈ S2, g2 z ∈ B2 := by
        intro z hz
        have hzs := (Finset.mem_filter.mp hz).1
        have hℓ0 : ell (f1 z) = 0 := (Finset.mem_filter.mp hz).2
        have hzS := (Finset.mem_filter.mp hzs).1
        have hqeq : z.1 q.1 = z.2 q.2 := (Finset.mem_filter.mp hzs).2
        have hzTT := (Finset.mem_filter.mp hzS).1
        have hsum := (Finset.mem_filter.mp hzS).2.1
        have hxA : ∀ j, z.1 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
        have hyA : ∀ j, z.2 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
        have hL := sum_fin3_pivot q.1 (fun j => P.eval (z.1 j : ℤ))
        have hR := sum_fin3_pivot q.2 (fun j => P.eval (z.2 j : ℤ))
        dsimp [ell, f1, p1, p2] at hℓ0
        rw [hL, hR] at hsum
        rw [hqeq] at hsum
        have hp11_eq : P.eval (z.1 p1.1 : ℤ) = P.eval (z.2 p2.1 : ℤ) := by linarith
        have hp22_eq : P.eval (z.2 p2.2 : ℤ) = P.eval (z.1 p1.2 : ℤ) := by linarith
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_product.mpr ⟨hxA q.1, Finset.mem_product.mpr ⟨hxA p1.2, hyA p2.1⟩⟩, ?_⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxA p1.1, hp11_eq⟩,
          Finset.mem_filter.mpr ⟨hyA p2.2, hp22_eq⟩⟩
      have hinj : Set.InjOn g2 (↑S2 : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
        intro z₁ hz₁ z₂ hz₂ h
        have hq₁ : z₁.1 q.1 = z₁.2 q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2
        have hq₂ : z₂.1 q.1 = z₂.2 q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2
        have hf : f2 z₁ = f2 z₂ := congrArg Sigma.fst h
        have hs : (z₁.1 p1.1, z₁.2 p2.2) = (z₂.1 p1.1, z₂.2 p2.2) := eq_of_heq (Sigma.ext_iff.mp h).2
        have hxq : z₁.1 q.1 = z₂.1 q.1 := congrArg (fun t => t.1) hf
        have hxp12 : z₁.1 p1.2 = z₂.1 p1.2 := congrArg (fun t => t.2.1) hf
        have hyp21 : z₁.2 p2.1 = z₂.2 p2.1 := congrArg (fun t => t.2.2) hf
        have hxp11 : z₁.1 p1.1 = z₂.1 p1.1 := congrArg Prod.fst hs
        have hyp22 : z₁.2 p2.2 = z₂.2 p2.2 := congrArg Prod.snd hs
        exact Prod.ext
          (tuple3_eq_of_pivot q.1 z₁.1 z₂.1 hxq hxp11 hxp12)
          (tuple3_eq_of_pivot q.2 z₁.2 z₂.2 (by rw [← hq₁, ← hq₂, hxq]) hyp21 hyp22)
      have hcard_le : S2.card ≤ B2.card := Finset.card_le_card_of_injOn g2 hmaps hinj
      have hB2 : (B2.card : ℝ) ≤ D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        have hnat : B2.card = ∑ w ∈ A3, ((evalFiberFin P A (P.eval (w.2.2 : ℤ))) ×ˢ
            (evalFiberFin P A (P.eval (w.2.1 : ℤ)))).card := Finset.card_sigma _ _
        rw [hnat, Nat.cast_sum]
        calc
          ∑ w ∈ A3, (((evalFiberFin P A (P.eval (w.2.2 : ℤ))) ×ˢ
              (evalFiberFin P A (P.eval (w.2.1 : ℤ)))).card : ℝ)
            ≤ ∑ _w ∈ A3, D ^ 2 := by
              apply Finset.sum_le_sum
              intro w _
              rw [Finset.card_product, Nat.cast_mul]
              have h1R : ((evalFiberFin P A (P.eval (w.2.2 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
                exact_mod_cast evalFiberFin_card_le P A (P.eval (w.2.2 : ℤ)) (by omega)
              have h2R : ((evalFiberFin P A (P.eval (w.2.1 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
                exact_mod_cast evalFiberFin_card_le P A (P.eval (w.2.1 : ℤ)) (by omega)
              change ((evalFiberFin P A (P.eval (w.2.2 : ℤ))).card : ℝ) ≤ D at h1R
              change ((evalFiberFin P A (P.eval (w.2.1 : ℤ))).card : ℝ) ≤ D at h2R
              nlinarith [hDpos]
          _ = (A3.card : ℝ) * D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = D ^ 2 * (A.card : ℝ) ^ 3 := by
              dsimp [A3]; rw [Finset.card_product, Finset.card_product]; push_cast; ring
          _ ≤ D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
              have hle : D ^ 2 * (A.card : ℝ) ^ 3 * 1 ≤ D ^ 2 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ ε :=
                mul_le_mul_of_nonneg_left hMε (mul_nonneg (sq_nonneg D) (pow_nonneg (Nat.cast_nonneg _) 3))
              linarith
      exact (Nat.cast_le.mpr hcard_le).trans hB2
    have hcard_union : ((slice q).card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      rw [hsplit]; exact_mod_cast Finset.card_union_le S1 S2
    linarith
  have hpairs_le : (pairs.card : ℝ) ≤ 9 := by
    have : pairs.card ≤ Fintype.card (Fin 3 × Fin 3) := Finset.card_le_univ _
    have hcard9 : Fintype.card (Fin 3 × Fin 3) = 9 := by simp [Fintype.card_prod]
    exact_mod_cast this.trans hcard9.le
  calc
    (S.card : ℝ) ≤ ((pairs.biUnion slice).card : ℝ) := by exact_mod_cast Finset.card_le_card hSsub
    _ ≤ ∑ q ∈ pairs, ((slice q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ pairs, ((Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
      Finset.sum_le_sum fun q _ => hslice_le q
    _ = (pairs.card : ℝ) * ((Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * ((Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hpairs_le (by positivity)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by dsimp [C]; ring

private theorem card_triple_rep_left (P : Polynomial ℤ) (hdeg : 4 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        ¬Function.Injective z.1)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨Cd, hCd, hdiff⟩ := diffPairs_eps_bound P (by omega) ε hε
  let D : ℝ := (P.natDegree : ℝ)
  let C : ℝ := 9 * (Cd + D ^ 2)
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast (by omega : 0 < P.natDegree)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, fun M hM A hA => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) hε.le
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧ ¬Function.Injective z.1)
  let pairs : Finset (Fin 3 × Fin 3) := univ.filter fun p => p.1 < p.2
  let slice (p : Fin 3 × Fin 3) := S.filter fun z => z.1 p.1 = z.1 p.2
  have hSsub : S ⊆ pairs.biUnion slice := by
    intro z hz
    obtain ⟨p, hp1, hp2⟩ := exists_dup_fin3 (Finset.mem_filter.mp hz).2.2
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1⟩,
      Finset.mem_filter.mpr ⟨hz, hp2⟩⟩
  have hslice_le (p : Fin 3 × Fin 3) (hp : p ∈ pairs) :
      ((slice p).card : ℝ) ≤ (Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    let r := remFin3 p
    let f1 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℕ × ℕ × ℕ := (z.1 p.1, z.2 0, z.2 1)
    let f2 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℕ × ℕ × ℕ := (z.1 p.1, z.2 0, z.2 2)
    let ell (w : ℕ × ℕ × ℕ) : ℤ := P.eval (w.2.1 : ℤ) + P.eval (w.2.2 : ℤ) - 2 * P.eval (w.1 : ℤ)
    let A3 := A ×ˢ A ×ˢ A
    let S1 := (slice p).filter fun z => ell (f1 z) ≠ 0
    let S2 := (slice p).filter fun z => ell (f1 z) = 0
    have hsplit : slice p = S1 ∪ S2 := by
      ext z; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
    have hS1_le : (S1.card : ℝ) ≤ Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      let A3nz := A3.filter fun w => ell w ≠ 0
      let g1 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Σ _ : ℕ × ℕ × ℕ, ℤ × ℤ :=
        ⟨f1 z, ((z.2 2 : ℤ), (z.1 r : ℤ))⟩
      let B1 := A3nz.sigma fun w => GoldbachPolyDiff.differencePairs P (liftSupport A) (ell w)
      have hmaps : ∀ z ∈ S1, g1 z ∈ B1 := by
        intro z hz
        have hzs := (Finset.mem_filter.mp hz).1
        have hℓ0 : ell (f1 z) ≠ 0 := (Finset.mem_filter.mp hz).2
        have hzS := (Finset.mem_filter.mp hzs).1
        have hdup : z.1 p.1 = z.1 p.2 := (Finset.mem_filter.mp hzs).2
        have hzTT := (Finset.mem_filter.mp hzS).1
        have hsum := (Finset.mem_filter.mp hzS).2.1
        have hxA : ∀ j, z.1 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
        have hyA : ∀ j, z.2 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA p.1, Finset.mem_product.mpr ⟨hyA 0, hyA 1⟩⟩, hℓ0⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_liftSupport.mpr ⟨z.2 2, hyA 2, rfl⟩,
            mem_liftSupport.mpr ⟨z.1 r, hxA r, rfl⟩⟩, ?_⟩
        have hL := sum_fin3_pair p hp_lt (fun j => P.eval (z.1 j : ℤ))
        have hR : (∑ j : Fin 3, P.eval (z.2 j : ℤ)) =
            P.eval (z.2 0 : ℤ) + P.eval (z.2 1 : ℤ) + P.eval (z.2 2 : ℤ) := Fin.sum_univ_three _
        dsimp [g1, ell, f1, r]
        rw [hL, hR] at hsum
        rw [hdup] at hsum ⊢
        linarith
      have hinj : Set.InjOn g1 (↑S1 : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
        intro z₁ hz₁ z₂ hz₂ h
        have hdup₁ : z₁.1 p.1 = z₁.1 p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2
        have hdup₂ : z₂.1 p.1 = z₂.1 p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2
        have hf : f1 z₁ = f1 z₂ := congrArg Sigma.fst h
        have hs : (((z₁.2 2 : ℤ), (z₁.1 r : ℤ)) : ℤ × ℤ) = ((z₂.2 2 : ℤ), (z₂.1 r : ℤ)) :=
          eq_of_heq (Sigma.ext_iff.mp h).2
        have hxp1 : z₁.1 p.1 = z₂.1 p.1 := congrArg (fun t => t.1) hf
        have hy0 : z₁.2 0 = z₂.2 0 := congrArg (fun t => t.2.1) hf
        have hy1 : z₁.2 1 = z₂.2 1 := congrArg (fun t => t.2.2) hf
        have hy2 : z₁.2 2 = z₂.2 2 := Int.ofNat.inj (congrArg Prod.fst hs)
        have hxr : z₁.1 r = z₂.1 r := Int.ofNat.inj (congrArg Prod.snd hs)
        exact Prod.ext
          (tuple3_eq_of_pair p hp_lt z₁.1 z₂.1 hxp1 (by rw [← hdup₁, ← hdup₂, hxp1]) hxr)
          (funext fun j => by fin_cases j <;> assumption)
      have hcard_le : S1.card ≤ B1.card := Finset.card_le_card_of_injOn g1 hmaps hinj
      have hB1 : (B1.card : ℝ) ≤ Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        have hnat : B1.card = ∑ w ∈ A3nz, (GoldbachPolyDiff.differencePairs P (liftSupport A) (ell w)).card :=
          Finset.card_sigma _ _
        rw [hnat, Nat.cast_sum]
        calc
          ∑ w ∈ A3nz, ((GoldbachPolyDiff.differencePairs P (liftSupport A) (ell w)).card : ℝ)
            ≤ ∑ _w ∈ A3nz, Cd * (M : ℝ) ^ ε := by
              apply Finset.sum_le_sum
              intro w hw
              have hw3 := (Finset.mem_filter.mp hw).1
              have hℓ0 := (Finset.mem_filter.mp hw).2
              rcases Finset.mem_product.mp hw3 with ⟨hw1, hw2⟩
              rcases Finset.mem_product.mp hw2 with ⟨hw2, hw3'⟩
              have hbd := nat_abs_add_sub_six_le M hM1 P hA hw2 hw3' hw1 hw1 hw1 hw1
                1 1 (-1) (-1) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              have hℓeq : ell w = 1 * P.eval (w.2.1 : ℤ) + 1 * P.eval (w.2.2 : ℤ) +
                  (-1) * P.eval (w.1 : ℤ) + (-1) * P.eval (w.1 : ℤ) + 0 * P.eval (w.1 : ℤ) + 0 * P.eval (w.1 : ℤ) := by
                dsimp [ell]; ring
              rw [hℓeq]
              exact hdiff M hM2 A hA _ (by rwa [← hℓeq]) (by simpa [hℓeq] using hbd)
          _ = (A3nz.card : ℝ) * (Cd * (M : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A3.card : ℝ) * (Cd * (M : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
          _ = Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
              dsimp [A3]; rw [Finset.card_product, Finset.card_product]; push_cast; ring
      exact (Nat.cast_le.mpr hcard_le).trans hB1
    have hS2_le : (S2.card : ℝ) ≤ D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      let g2 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Σ _ : ℕ × ℕ × ℕ, ℕ × ℕ :=
        ⟨f2 z, (z.1 r, z.2 1)⟩
      let B2 := A3.sigma fun w =>
        (evalFiberFin P A (P.eval (w.2.2 : ℤ))) ×ˢ
        (evalFiberFin P A (2 * P.eval (w.1 : ℤ) - P.eval (w.2.1 : ℤ)))
      have hmaps : ∀ z ∈ S2, g2 z ∈ B2 := by
        intro z hz
        have hzs := (Finset.mem_filter.mp hz).1
        have hℓ0 : ell (f1 z) = 0 := (Finset.mem_filter.mp hz).2
        have hzS := (Finset.mem_filter.mp hzs).1
        have hdup : z.1 p.1 = z.1 p.2 := (Finset.mem_filter.mp hzs).2
        have hzTT := (Finset.mem_filter.mp hzS).1
        have hsum := (Finset.mem_filter.mp hzS).2.1
        have hxA : ∀ j, z.1 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
        have hyA : ∀ j, z.2 j ∈ A := fun j => (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
        have hL := sum_fin3_pair p hp_lt (fun j => P.eval (z.1 j : ℤ))
        have hR : (∑ j : Fin 3, P.eval (z.2 j : ℤ)) =
            P.eval (z.2 0 : ℤ) + P.eval (z.2 1 : ℤ) + P.eval (z.2 2 : ℤ) := Fin.sum_univ_three _
        dsimp [ell, f1, r] at hℓ0
        rw [hL, hR] at hsum
        rw [hdup] at hsum hℓ0
        have hxr_eq : P.eval (z.1 r : ℤ) = P.eval (z.2 2 : ℤ) := by linarith
        have hy1_eq : P.eval (z.2 1 : ℤ) = 2 * P.eval (z.1 p.1 : ℤ) - P.eval (z.2 0 : ℤ) := by
          rw [hdup]; linarith
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_product.mpr ⟨hxA p.1, Finset.mem_product.mpr ⟨hyA 0, hyA 2⟩⟩, ?_⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxA r, hxr_eq⟩,
          Finset.mem_filter.mpr ⟨hyA 1, hy1_eq⟩⟩
      have hinj : Set.InjOn g2 (↑S2 : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
        intro z₁ hz₁ z₂ hz₂ h
        have hdup₁ : z₁.1 p.1 = z₁.1 p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2
        have hdup₂ : z₂.1 p.1 = z₂.1 p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2
        have hf : f2 z₁ = f2 z₂ := congrArg Sigma.fst h
        have hs : (z₁.1 r, z₁.2 1) = (z₂.1 r, z₂.2 1) := eq_of_heq (Sigma.ext_iff.mp h).2
        have hxp1 : z₁.1 p.1 = z₂.1 p.1 := congrArg (fun t => t.1) hf
        have hy0 : z₁.2 0 = z₂.2 0 := congrArg (fun t => t.2.1) hf
        have hy2 : z₁.2 2 = z₂.2 2 := congrArg (fun t => t.2.2) hf
        have hxr : z₁.1 r = z₂.1 r := congrArg Prod.fst hs
        have hy1 : z₁.2 1 = z₂.2 1 := congrArg Prod.snd hs
        exact Prod.ext
          (tuple3_eq_of_pair p hp_lt z₁.1 z₂.1 hxp1 (by rw [← hdup₁, ← hdup₂, hxp1]) hxr)
          (funext fun j => by fin_cases j <;> assumption)
      have hcard_le : S2.card ≤ B2.card := Finset.card_le_card_of_injOn g2 hmaps hinj
      have hB2 : (B2.card : ℝ) ≤ D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        have hnat : B2.card = ∑ w ∈ A3, ((evalFiberFin P A (P.eval (w.2.2 : ℤ))) ×ˢ
            (evalFiberFin P A (2 * P.eval (w.1 : ℤ) - P.eval (w.2.1 : ℤ)))).card := Finset.card_sigma _ _
        rw [hnat, Nat.cast_sum]
        calc
          ∑ w ∈ A3, (((evalFiberFin P A (P.eval (w.2.2 : ℤ))) ×ˢ
              (evalFiberFin P A (2 * P.eval (w.1 : ℤ) - P.eval (w.2.1 : ℤ)))).card : ℝ)
            ≤ ∑ _w ∈ A3, D ^ 2 := by
              apply Finset.sum_le_sum
              intro w _
              rw [Finset.card_product, Nat.cast_mul]
              have h1R : ((evalFiberFin P A (P.eval (w.2.2 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
                exact_mod_cast evalFiberFin_card_le P A (P.eval (w.2.2 : ℤ)) (by omega)
              have h2R : ((evalFiberFin P A (2 * P.eval (w.1 : ℤ) - P.eval (w.2.1 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
                exact_mod_cast evalFiberFin_card_le P A (2 * P.eval (w.1 : ℤ) - P.eval (w.2.1 : ℤ)) (by omega)
              change ((evalFiberFin P A (P.eval (w.2.2 : ℤ))).card : ℝ) ≤ D at h1R
              change ((evalFiberFin P A (2 * P.eval (w.1 : ℤ) - P.eval (w.2.1 : ℤ))).card : ℝ) ≤ D at h2R
              nlinarith [hDpos]
          _ = (A3.card : ℝ) * D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = D ^ 2 * (A.card : ℝ) ^ 3 := by
              dsimp [A3]; rw [Finset.card_product, Finset.card_product]; push_cast; ring
          _ ≤ D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
              have hle : D ^ 2 * (A.card : ℝ) ^ 3 * 1 ≤ D ^ 2 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ ε :=
                mul_le_mul_of_nonneg_left hMε (mul_nonneg (sq_nonneg D) (pow_nonneg (Nat.cast_nonneg _) 3))
              linarith
      exact (Nat.cast_le.mpr hcard_le).trans hB2
    have hcard_union : ((slice p).card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      rw [hsplit]; exact_mod_cast Finset.card_union_le S1 S2
    linarith
  have hpairs_le : (pairs.card : ℝ) ≤ 9 := by
    have : pairs.card ≤ Fintype.card (Fin 3 × Fin 3) := Finset.card_le_univ _
    have hcard9 : Fintype.card (Fin 3 × Fin 3) = 9 := by simp [Fintype.card_prod]
    exact_mod_cast this.trans hcard9.le
  calc
    (S.card : ℝ) ≤ ((pairs.biUnion slice).card : ℝ) := by exact_mod_cast Finset.card_le_card hSsub
    _ ≤ ∑ p ∈ pairs, ((slice p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, ((Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
      Finset.sum_le_sum fun p hp => hslice_le p hp
    _ = (pairs.card : ℝ) * ((Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * ((Cd + D ^ 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hpairs_le (by positivity)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by dsimp [C]; ring

end Goldbach1b34Proof

theorem Conjectures.Cuts.Task733b3154d864a8789ba8886e :
  ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧ (∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ) ∧
        ((∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2) ∨
          ¬Function.Injective z.1 ∨ ¬Function.Injective z.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, hsh⟩ := Goldbach1b34Proof.card_triple_shared P hdeg ε hε
  obtain ⟨C₂, hC₂, hrep⟩ := Goldbach1b34Proof.card_triple_rep_left P hdeg ε hε
  refine ⟨C₁ + 2 * C₂, by linarith, fun M hM A hA => ?_⟩
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S_sh := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    (∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2))
  let S_r1 := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    ¬Function.Injective z.1)
  let S_r2 := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    ¬Function.Injective z.2)
  let S_all := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ)) = (∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    (∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ) ∧
    ((∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2) ∨ ¬Function.Injective z.1 ∨ ¬Function.Injective z.2))
  have hsub : S_all ⊆ S_sh ∪ (S_r1 ∪ S_r2) := by
    intro z hz
    have hzTT := (Finset.mem_filter.mp hz).1
    have hzw := (Finset.mem_filter.mp hz).2.1
    have hcond := (Finset.mem_filter.mp hz).2.2.2
    rcases hcond with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hzw, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hzw, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hzw, h3⟩))
  have hr2_le : S_r2.card ≤ S_r1.card := by
    refine Finset.card_le_card_of_injOn Prod.swap (fun z hz => ?_) (fun z₁ _ z₂ _ h => Prod.swap_injective h)
    have hzTT := (Finset.mem_filter.mp hz).1
    have hzw := (Finset.mem_filter.mp hz).2.1
    have hni := (Finset.mem_filter.mp hz).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hzTT).2, (Finset.mem_product.mp hzTT).1⟩,
      hzw.symm, hni⟩
  have h1 : S_all.card ≤ S_sh.card + (S_r1.card + S_r1.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hr2_le _)) _))
  have hle : (S_all.card : ℝ) ≤ (S_sh.card : ℝ) + ((S_r1.card : ℝ) + (S_r1.card : ℝ)) := by
    exact_mod_cast h1
  have hsh_bd := hsh M hM A hA
  have hr1_bd := hrep M hM A hA
  change (S_all.card : ℝ) ≤ _
  linarith
