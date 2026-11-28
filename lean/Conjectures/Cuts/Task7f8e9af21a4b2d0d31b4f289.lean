import Mathlib

namespace GoldbachChild1Base

namespace GoldbachPolynomialDifference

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
  have hC : ((Polynomial.C u : Polynomial ℤ).coeff k) = 0 := by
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

theorem differencePairs_zero_le (P : Polynomial ℤ) (A : Finset ℤ)
    (hdegree : 0 < P.natDegree) :
    (differencePairs P A 0).card ≤ A.card * P.natDegree := by
  let T (b : ℤ) := A.filter fun d => P.eval d = P.eval b
  let f (x : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨x.1,x.2⟩
  have hm (x : ℤ × ℤ) (hx : x ∈ differencePairs P A 0) : f x ∈ A.sigma T := by
    have h := Finset.mem_filter.mp hx
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp h.1
    exact Finset.mem_sigma.mpr ⟨hb, Finset.mem_filter.mpr ⟨hd, sub_eq_zero.mp h.2⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h)
      (congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h)
  calc
    _ ≤ (A.sigma T).card := Finset.card_le_card_of_injOn f hm hi.injOn
    _ = ∑ b ∈ A, (T b).card := Finset.card_sigma _ _
    _ ≤ ∑ _b ∈ A, P.natDegree :=
      Finset.sum_le_sum fun b _ => evalFiber_card_le P A (P.eval b) hdegree
    _ = _ := by simp

end GoldbachPolynomialDifference



namespace GoldbachPolynomialMagnitude

open Finset

noncomputable def coefficientBound (P : Polynomial ℤ) : ℝ :=
  2 * (1 + ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|)

theorem coefficientBound_pos (P : Polynomial ℤ) : 0 < coefficientBound P := by
  unfold coefficientBound
  positivity

private theorem eval_magnitude (P : Polynomial ℤ) (M a : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) :
    |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤
      (∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|) * (M : ℝ)^P.natDegree := by
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast ha
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  calc
    |∑ i ∈ range (P.natDegree+1), (P.coeff i : ℝ) * (a : ℝ)^i|
      ≤ ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ) * (a : ℝ)^i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)| * (M : ℝ)^P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ)^i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg a) haR i).trans
          (pow_le_pow_right₀ hMR (by simpa using mem_range.mp hi))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

theorem natAbs_eval_sub_le (P : Polynomial ℤ) (M a c : ℕ)
    (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ) ≤
      coefficientBound P * (M : ℝ)^P.natDegree := by
  let S : ℝ := ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|
  have haMag : |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ)^P.natDegree := eval_magnitude P M a hM ha
  have hcMag : |(((P.eval (c : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ)^P.natDegree := eval_magnitude P M c hM hc
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  calc
    _ ≤ |(((P.eval (a : ℤ) : ℤ) : ℝ))| + |(((P.eval (c : ℤ) : ℤ) : ℝ))| := abs_sub _ _
    _ ≤ S * (M : ℝ)^P.natDegree + S * (M : ℝ)^P.natDegree := add_le_add haMag hcMag
    _ ≤ _ := by
      change _ ≤ 2*(1+S) * (M : ℝ)^P.natDegree
      nlinarith only [show 0 ≤ (M : ℝ)^P.natDegree by positivity]

theorem rpow_natAbs_eval_sub_le (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (M a c : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ)^(ε/(P.natDegree : ℝ)) ≤
      (coefficientBound P)^(ε/(P.natDegree : ℝ)) * (M : ℝ)^ε := by
  have hD : 0 < (P.natDegree : ℝ) := by exact_mod_cast hP
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hε.le hD.le
  change _ ^ δ ≤ (coefficientBound P)^δ * (M : ℝ)^ε
  calc
    _ ≤ (coefficientBound P * (M : ℝ)^P.natDegree)^δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (natAbs_eval_sub_le P M a c hM ha hc) hδ
    _ = _ := by
      rw [Real.mul_rpow (coefficientBound_pos P).le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast_mul (by positivity)]
      congr 1
      dsimp [δ]
      field_simp

end GoldbachPolynomialMagnitude


namespace GoldbachPolynomialDivisors

open Finset Filter Topology
open scoped BigOperators

private theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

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
    have h1 : 1 < δ * (K : ℝ) := (div_lt_iff₀ hδ).mp hK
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

end GoldbachPolynomialDivisors


namespace GoldbachPolyCollision

open Finset Polynomial

/-- View the finite natural support inside the integer polynomial domain. -/
def liftSupport (A : Finset ℕ) : Finset ℤ :=
  A.map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

theorem mem_liftSupport {A : Finset ℕ} {z : ℤ} :
    z ∈ liftSupport A ↔ ∃ a ∈ A, (a : ℤ) = z :=
  mem_map

theorem liftSupport_card (A : Finset ℕ) : (liftSupport A).card = A.card :=
  card_map _

/-- The polynomial value at the second index minus the value at the first. -/
def evalDifference (P : Polynomial ℤ) (z : ℤ × ℤ) : ℤ :=
  P.eval z.2 - P.eval z.1

/-- Move the two right-side terms across the equality to count differences. -/
theorem collision_card_eq_difference_pairs (P : Polynomial ℤ) (A : Finset ℕ) :
    let wt := fun x : Fin 2 → ↥A => ∑ i, P.eval ((x i : ℕ) : ℤ)
    ((univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
      (fun z => wt z.1 = wt z.2)).card =
      (((liftSupport A ×ˢ liftSupport A) ×ˢ (liftSupport A ×ˢ liftSupport A)).filter
        (fun z => evalDifference P z.1 = evalDifference P z.2)).card := by
  classical
  dsimp only
  let reorder (z : (Fin 2 → ↥A) × (Fin 2 → ↥A)) : (ℤ × ℤ) × (ℤ × ℤ) :=
    ((((z.2 0 : ℕ) : ℤ), ((z.1 0 : ℕ) : ℤ)), (((z.1 1 : ℕ) : ℤ), ((z.2 1 : ℕ) : ℤ)))
  have hmem (a : ↥A) : ((a : ℕ) : ℤ) ∈ liftSupport A :=
    mem_liftSupport.mpr ⟨a, a.property, rfl⟩
  apply Finset.card_bij (fun z _ => reorder z)
  · intro z hz
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨hmem _, hmem _⟩,
        mem_product.mpr ⟨hmem _, hmem _⟩⟩
    · have h := (mem_filter.mp hz).2
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
      dsimp only [reorder, evalDifference]
      linarith only [h]
  · intro x _ y _ h
    apply Prod.ext
    · funext i
      apply Subtype.ext
      fin_cases i
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.2) h)
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.2.1) h)
    · funext i
      apply Subtype.ext
      fin_cases i
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.1) h)
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.2.2) h)
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    obtain ⟨h11,h12⟩ := mem_product.mp h1
    obtain ⟨h21,h22⟩ := mem_product.mp h2
    rcases z with ⟨⟨z11,z12⟩,⟨z21,z22⟩⟩
    obtain ⟨c,hc,rfl⟩ := mem_liftSupport.mp h11
    obtain ⟨a,ha,rfl⟩ := mem_liftSupport.mp h12
    obtain ⟨b,hb,rfl⟩ := mem_liftSupport.mp h21
    obtain ⟨d,hd,rfl⟩ := mem_liftSupport.mp h22
    let lhs : Fin 2 → ↥A := ![⟨a,ha⟩, ⟨b,hb⟩]
    let rhs : Fin 2 → ↥A := ![⟨c,hc⟩, ⟨d,hd⟩]
    refine ⟨(lhs,rhs), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [Fin.sum_univ_two, lhs, rhs, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [evalDifference] at h
    linarith only [h]

/-- Count ordered equal-value pairs by fixing their first member. -/
theorem card_equal_fibers_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (g : α → β) :
    ((S ×ˢ S).filter (fun p => g p.1 = g p.2)).card =
      ∑ x ∈ S, (S.filter (fun y => g y = g x)).card := by
  let R := (S ×ˢ S).filter (fun p => g p.1 = g p.2)
  have hR : R.filter (fun p => p.1 ∈ S) = R :=
    filter_eq_self.mpr (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
  change R.card = _
  rw [← hR, ← sum_card_fiberwise_eq_card_filter R S Prod.fst]
  apply sum_congr rfl
  intro x hx
  let e : α ↪ α × α := ⟨fun y => (x,y), fun _ _ h => congrArg Prod.snd h⟩
  rw [← card_map (s := S.filter (fun y => g y = g x)) e]
  congr 1
  ext p
  rcases p with ⟨a,b⟩
  simp only [R, mem_filter, mem_product, mem_map]
  constructor
  · rintro ⟨⟨⟨_,hb⟩,h⟩,rfl⟩
    exact ⟨b,⟨hb,h.symm⟩,rfl⟩
  · rintro ⟨y,⟨hy,h⟩,he⟩
    change (x,y) = (a,b) at he
    cases he
    exact ⟨⟨⟨hx,hy⟩,h.symm⟩,rfl⟩

/-- The frozen collision count as a sum of ordered difference-fiber sizes. -/
theorem collision_card_eq_difference_sum (P : Polynomial ℤ) (A : Finset ℕ) :
    let wt := fun x : Fin 2 → ↥A => ∑ i, P.eval ((x i : ℕ) : ℤ)
    let B := liftSupport A
    ((univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
      (fun z => wt z.1 = wt z.2)).card =
        ∑ z ∈ B ×ˢ B, ((B ×ˢ B).filter (fun w => evalDifference P w = evalDifference P z)).card := by
  exact (collision_card_eq_difference_pairs P A).trans
    (card_equal_fibers_sum (liftSupport A ×ˢ liftSupport A) (evalDifference P))

end GoldbachPolyCollision

namespace GoldbachPolyCollisionAggregation

open Finset GoldbachPolynomialDifference

/-- A bound on every nonzero fibre and a separate bound on the zero fibre. -/
theorem aggregate (P : Polynomial ℤ) (A : Finset ℤ) (hP : 0 < P.natDegree)
    (B : ℝ) (hB : 0 ≤ B)
    (hnonzero : ∀ x ∈ A ×ˢ A, P.eval x.2 - P.eval x.1 ≠ 0 →
      ((differencePairs P A (P.eval x.2 - P.eval x.1)).card : ℝ) ≤ B) :
    (∑ x ∈ A ×ˢ A, ((differencePairs P A (P.eval x.2 - P.eval x.1)).card : ℝ)) ≤
      ((P.natDegree : ℝ)^2 + B) * (A.card : ℝ)^2 := by
  let S := A ×ˢ A
  let f (x : ℤ × ℤ) := P.eval x.2 - P.eval x.1
  let g (x : ℤ × ℤ) := ((differencePairs P A (f x)).card : ℝ)
  let Z := S.filter (fun x => f x = 0)
  let U := S.filter (fun x => f x ≠ 0)
  have hZ : Z = differencePairs P A 0 := rfl
  have hC : (Z.card : ℝ) ≤ (P.natDegree : ℝ) * (A.card : ℝ) := by
    rw [hZ, ← Nat.cast_mul]
    exact_mod_cast (show _ ≤ P.natDegree * A.card by
      simpa only [mul_comm] using differencePairs_zero_le P A hP)
  have hzero : (∑ x ∈ Z, g x) = (Z.card : ℝ)^2 := by
    calc
      _ = ∑ _x ∈ Z, (Z.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [g]
        rw [(Finset.mem_filter.mp hx).2, hZ]
      _ = _ := by simp [nsmul_eq_mul, pow_two]
  have hU : (U.card : ℝ) ≤ (A.card : ℝ)^2 := by
    rw [pow_two, ← Nat.cast_mul, ← Finset.card_product]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
  have hup : (∑ x ∈ U, g x) ≤ (U.card : ℝ) * B := calc
    _ ≤ ∑ _x ∈ U, B := Finset.sum_le_sum (fun x hx =>
      hnonzero x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    _ = _ := by simp [nsmul_eq_mul]
  change (∑ x ∈ S, g x) ≤ _
  calc
    _ = (∑ x ∈ Z, g x) + (∑ x ∈ U, g x) :=
      (Finset.sum_filter_add_sum_filter_not S (fun x => f x = 0) g).symm
    _ ≤ (Z.card : ℝ)^2 + (U.card : ℝ) * B := add_le_add hzero.le hup
    _ ≤ ((P.natDegree : ℝ) * (A.card : ℝ))^2 + (A.card : ℝ)^2 * B :=
      (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2) (mul_le_mul_of_nonneg_right hU hB))
    _ = _ := by ring

end GoldbachPolyCollisionAggregation

open Finset GoldbachPolynomialDifference GoldbachPolynomialMagnitude GoldbachPolyCollision

theorem pair_collision_two_bound : (∀ (x1 : Polynomial ℤ),   (2 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (2 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (2 : ℕ) → ↥x8) => ∑ x11 : Fin (2 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (2 : ℕ) → ↥x8) × (Fin (2 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (2 : ℕ)) := by
  intro P hdegree ε hε
  have hP : 0 < P.natDegree := by omega
  let D : ℝ := P.natDegree
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast hP
  let δ : ℝ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  obtain ⟨C, hC, hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound hδ
  let T := 2*D*C*(coefficientBound P)^δ
  have hK : 0 < coefficientBound P := coefficientBound_pos P
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨D^2+T, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpow : 1 ≤ (M : ℝ)^ε := Real.one_le_rpow hMR hε.le
  let B := liftSupport A
  have hBcard : (B.card : ℝ) = A.card := by
    exact_mod_cast liftSupport_card A
  have hcount := collision_card_eq_difference_sum P A
  dsimp only at hcount ⊢
  rw [hcount]
  push_cast
  have H (z : ℤ × ℤ) (hz : z ∈ B ×ˢ B) (hu : P.eval z.2 - P.eval z.1 ≠ 0) :
      ((differencePairs P B (P.eval z.2 - P.eval z.1)).card : ℝ) ≤ T*(M : ℝ)^ε := by
    obtain ⟨z1,z2⟩ := z
    obtain ⟨hz1,hz2⟩ := Finset.mem_product.mp hz
    obtain ⟨c,hc,rfl⟩ := mem_liftSupport.mp hz1
    obtain ⟨a,ha,rfl⟩ := mem_liftSupport.mp hz2
    let u := P.eval (a : ℤ) - P.eval (c : ℤ)
    change u ≠ 0 at hu
    change ((differencePairs P B u).card : ℝ) ≤ T*(M : ℝ)^ε
    have hm : 0 < u.natAbs := Int.natAbs_pos.mpr hu
    have huMag : (u.natAbs : ℝ)^δ ≤ (coefficientBound P)^δ * (M : ℝ)^ε :=
      rpow_natAbs_eval_sub_le P hP ε hε M a c hM1
        (mem_Icc.mp (hA ha)).2 (mem_Icc.mp (hA hc)).2
    calc
      _ ≤ 2*D*(u.natAbs.divisors.card : ℝ) := by
        dsimp only [D]
        exact_mod_cast differencePairs_card_le P B u hdegree hu
      _ ≤ 2*D*(C*(u.natAbs : ℝ)^δ) := by gcongr; exact hdiv _ hm
      _ ≤ 2*D*(C*((coefficientBound P)^δ*(M : ℝ)^ε)) := by gcongr
      _ = _ := by dsimp [T]; ring
  have hagg := GoldbachPolyCollisionAggregation.aggregate P B hP
    (T*(M : ℝ)^ε) (by positivity) H
  change (∑ z ∈ B ×ˢ B, ((differencePairs P B (P.eval z.2 - P.eval z.1)).card : ℝ)) ≤ _
  have hscaled : D^2 ≤ D^2*(M : ℝ)^ε := le_mul_of_one_le_right (sq_nonneg D) hpow
  calc
    _ ≤ (D^2 + T*(M : ℝ)^ε) * (B.card : ℝ)^2 := hagg
    _ ≤ (D^2*(M : ℝ)^ε + T*(M : ℝ)^ε) * (B.card : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (add_le_add_left hscaled _) (sq_nonneg _)
    _ = _ := by rw [hBcard]; ring

end GoldbachChild1Base

namespace GoldbachChildLocalPoly2

open Finset Polynomial
open scoped BigOperators

private theorem two_complement_pair (i₁ i₂ : Fin 4) (hi : i₁ ≠ i₂) :
    ∃ i₃ i₄ : Fin 4, i₃ ≠ i₄ ∧
      (∀ k : Fin 4, k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄) := by
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | exact absurd rfl hi
    | exact ⟨0, 1, by decide, fun k => by fin_cases k <;> decide⟩
    | exact ⟨0, 2, by decide, fun k => by fin_cases k <;> decide⟩
    | exact ⟨0, 3, by decide, fun k => by fin_cases k <;> decide⟩
    | exact ⟨1, 2, by decide, fun k => by fin_cases k <;> decide⟩
    | exact ⟨1, 3, by decide, fun k => by fin_cases k <;> decide⟩
    | exact ⟨2, 3, by decide, fun k => by fin_cases k <;> decide⟩

private theorem four_disj_of_cover (a₁ a₂ a₃ a₄ : Fin 4)
    (hcov : ∀ k : Fin 4, k = a₁ ∨ k = a₂ ∨ k = a₃ ∨ k = a₄) :
    a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ := by
  have hcard : ({a₁, a₂, a₃, a₄} : Finset (Fin 4)).card = 4 := by
    have huniv : ({a₁, a₂, a₃, a₄} : Finset (Fin 4)) = Finset.univ := by
      ext k; simp [hcov k]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hle3 (x y z : Fin 4) : ({x, y, z} : Finset (Fin 4)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h
    have he : ({a₁, a₂, a₁, a₄} : Finset (Fin 4)) = {a₁, a₂, a₄} := by ext k; simp; tauto
    have h4 : ({a₁, a₂, a₄} : Finset (Fin 4)).card = 4 := he ▸ hcard
    have h3 := hle3 a₁ a₂ a₄
    omega
  · intro h; subst h
    have he : ({a₁, a₂, a₃, a₁} : Finset (Fin 4)) = {a₁, a₂, a₃} := by ext k; simp; tauto
    have h4 : ({a₁, a₂, a₃} : Finset (Fin 4)).card = 4 := he ▸ hcard
    have h3 := hle3 a₁ a₂ a₃
    omega
  · intro h; subst h
    have he : ({a₁, a₂, a₂, a₄} : Finset (Fin 4)) = {a₁, a₂, a₄} := by ext k; simp; tauto
    have h4 : ({a₁, a₂, a₄} : Finset (Fin 4)).card = 4 := he ▸ hcard
    have h3 := hle3 a₁ a₂ a₄
    omega
  · intro h; subst h
    have he : ({a₁, a₂, a₃, a₂} : Finset (Fin 4)) = {a₁, a₂, a₃} := by ext k; simp; tauto
    have h4 : ({a₁, a₂, a₃} : Finset (Fin 4)).card = 4 := he ▸ hcard
    have h3 := hle3 a₁ a₂ a₃
    omega

theorem prove_local_poly2 : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | (6 : ℕ) ≤ (Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ).card};                   (↑{x15 ∈ x14 | ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 ∧ x17.1 ≠ x17.2 ∧ Polynomial.eval (↑(x15.1 x16.1) : ℤ) x1 + Polynomial.eval (↑(x15.1 x16.2) : ℤ) x1 = Polynomial.eval (↑(x15.2 x17.1) : ℤ) x1 + Polynomial.eval (↑(x15.2 x17.2) : ℤ) x1}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₂, hC₂, b2⟩ := GoldbachChild1Base.pair_collision_two_bound P (by omega) (ε / 2) (by positivity)
  refine ⟨256 * C₂ ^ 2, by positivity, ?_⟩
  intro M hM A hA
  dsimp only
  have hb2 := b2 M hM A hA
  dsimp only at hb2
  let T : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A)
  let w : (Fin 4 → ℕ) → ℤ := fun u => ∑ j : Fin 4, P.eval (u j : ℤ)
  let Pairℕ := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
    P.eval (p.1.1 : ℤ) + P.eval (p.1.2 : ℤ) = P.eval (p.2.1 : ℤ) + P.eval (p.2.2 : ℤ)
  have hPair_le : (Pairℕ.card : ℝ) ≤ C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
    by_cases hAne : A.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hAne
      let mkSub (n : ℕ) : ↥A := if h : n ∈ A then ⟨n, h⟩ else ⟨a₀, ha₀⟩
      let toColl (p : (ℕ × ℕ) × (ℕ × ℕ)) : (Fin 2 → ↥A) × (Fin 2 → ↥A) :=
        (![mkSub p.1.1, mkSub p.1.2], ![mkSub p.2.1, mkSub p.2.2])
      have hcard_le : ∀ Q : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A)),
          (∀ q, q ∈ Q ↔
            (∑ i : Fin 2, P.eval ((q.1 i : ℕ) : ℤ)) =
              ∑ i : Fin 2, P.eval ((q.2 i : ℕ) : ℤ)) →
          Pairℕ.card ≤ Q.card := by
        intro Q hQ
        apply Finset.card_le_card_of_injOn toColl
        · intro p hp
          obtain ⟨hprod, heq⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp1
          obtain ⟨hc, hd⟩ := Finset.mem_product.mp hp2
          refine (hQ (toColl p)).mpr ?_
          simp only [Fin.sum_univ_two, toColl, Matrix.cons_val_zero, Matrix.cons_val_one,
            mkSub, dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd]
          exact heq
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp1₁, hp2₁⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
          obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hp1₁
          obtain ⟨hc₁, hd₁⟩ := Finset.mem_product.mp hp2₁
          obtain ⟨hp1₂, hp2₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
          obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hp1₂
          obtain ⟨hc₂, hd₂⟩ := Finset.mem_product.mp hp2₂
          have e11 := congrArg (fun q : (Fin 2 → ↥A) × (Fin 2 → ↥A) => (q.1 0 : ℕ)) heq
          have e12 := congrArg (fun q : (Fin 2 → ↥A) × (Fin 2 → ↥A) => (q.1 1 : ℕ)) heq
          have e21 := congrArg (fun q : (Fin 2 → ↥A) × (Fin 2 → ↥A) => (q.2 0 : ℕ)) heq
          have e22 := congrArg (fun q : (Fin 2 → ↥A) × (Fin 2 → ↥A) => (q.2 1 : ℕ)) heq
          simp only [toColl, Matrix.cons_val_zero, Matrix.cons_val_one, mkSub,
            dif_pos ha₁, dif_pos ha₂, dif_pos hb₁, dif_pos hb₂,
            dif_pos hc₁, dif_pos hc₂, dif_pos hd₁, dif_pos hd₂] at e11 e12 e21 e22
          exact Prod.ext (Prod.ext e11 e12) (Prod.ext e21 e22)
      refine le_trans (Nat.cast_le.mpr (hcard_le _ ?_)) hb2
      intro q
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    · have hP0 : Pairℕ = ∅ := by
        ext p
        simp only [Pairℕ, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨ha, _⟩, _⟩, _⟩
          exact absurd ⟨_, ha⟩ hAne
        · intro hx
          simp at hx
      rw [hP0, Finset.card_empty, Nat.cast_zero]
      positivity
  have hbound_G (G : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)))
      (hG : ∀ z ∈ G, z ∈ T.product T ∧ w z.1 = w z.2 ∧
        ∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) =
            P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ)) :
      G.card ≤ 256 * (Pairℕ.card * Pairℕ.card) := by
    let Pos := (Finset.univ : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))).filter
      fun c => c.1.1 ≠ c.1.2 ∧ c.2.1 ≠ c.2.2
    let slice (c : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
      G.filter fun z =>
        P.eval (z.1 c.1.1 : ℤ) + P.eval (z.1 c.1.2 : ℤ) =
          P.eval (z.2 c.2.1 : ℤ) + P.eval (z.2 c.2.2 : ℤ)
    have hcover : G ⊆ Pos.biUnion slice := by
      intro z hz
      obtain ⟨_, _, p₁, p₂, hp₁, hp₂, heq⟩ := hG z hz
      exact Finset.mem_biUnion.mpr ⟨(p₁, p₂),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁, hp₂⟩,
        Finset.mem_filter.mpr ⟨hz, heq⟩⟩
    have hslice_le : ∀ c ∈ Pos, (slice c).card ≤ Pairℕ.card * Pairℕ.card := by
      intro c hc
      rcases c with ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
      obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hc
      obtain ⟨i₃, i₄, hi34, hcovI⟩ := two_complement_pair i₁ i₂ hi
      obtain ⟨j₃, j₄, hj34, hcovJ⟩ := two_complement_pair j₁ j₂ hj
      have hdisjI := four_disj_of_cover i₁ i₂ i₃ i₄ hcovI
      have hdisjJ := four_disj_of_cover j₁ j₂ j₃ j₄ hcovJ
      have hsum4_eq (u : Fin 4 → ℕ) (a₁ a₂ a₃ a₄ : Fin 4)
          (hcov : ∀ k : Fin 4, k = a₁ ∨ k = a₂ ∨ k = a₃ ∨ k = a₄)
          (h12 : a₁ ≠ a₂) (h34 : a₃ ≠ a₄)
          (hdisj : a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄) :
          w u = P.eval (u a₁ : ℤ) + P.eval (u a₂ : ℤ) + P.eval (u a₃ : ℤ) + P.eval (u a₄ : ℤ) := by
        obtain ⟨h13, h14, h23, h24⟩ := hdisj
        have huniv : ({a₁, a₂, a₃, a₄} : Finset (Fin 4)) = Finset.univ := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          exact hcov k
        have hs3 : a₃ ∉ ({a₄} : Finset (Fin 4)) := by simp [h34]
        have hs2 : a₂ ∉ ({a₃, a₄} : Finset (Fin 4)) := by simp [h23, h24]
        have hs1 : a₁ ∉ ({a₂, a₃, a₄} : Finset (Fin 4)) := by simp [h12, h13, h14]
        dsimp only [w]
        rw [← huniv, Finset.sum_insert hs1, Finset.sum_insert hs2, Finset.sum_insert hs3,
          Finset.sum_singleton]
        ring
      let embed (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
          ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) :=
        (((z.1 i₁, z.1 i₂), (z.2 j₁, z.2 j₂)), ((z.1 i₃, z.1 i₄), (z.2 j₃, z.2 j₄)))
      rw [← Finset.card_product Pairℕ Pairℕ]
      apply Finset.card_le_card_of_injOn embed
      · intro z hz
        obtain ⟨hzG, hpair1⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzT, hweq, _⟩ := hG z hzG
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzT
        have hz1A := Fintype.mem_piFinset.mp hz1
        have hz2A := Fintype.mem_piFinset.mp hz2
        have hw1 := hsum4_eq z.1 i₁ i₂ i₃ i₄ hcovI hi hi34 hdisjI
        have hw2 := hsum4_eq z.2 j₁ j₂ j₃ j₄ hcovJ hj hj34 hdisjJ
        have hpair2 : P.eval (z.1 i₃ : ℤ) + P.eval (z.1 i₄ : ℤ) =
            P.eval (z.2 j₃ : ℤ) + P.eval (z.2 j₄ : ℤ) := by
          linarith only [hweq, hw1, hw2, hpair1]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hz1A i₁, hz1A i₂⟩,
               Finset.mem_product.mpr ⟨hz2A j₁, hz2A j₂⟩⟩, hpair1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hz1A i₃, hz1A i₄⟩,
               Finset.mem_product.mpr ⟨hz2A j₃, hz2A j₄⟩⟩, hpair2⟩⟩
      · intro z₁ _ z₂ _ heq
        apply Prod.ext
        · funext k
          rcases hcovI k with rfl | rfl | rfl | rfl
          · exact congrArg (fun p => p.1.1.1) heq
          · exact congrArg (fun p => p.1.1.2) heq
          · exact congrArg (fun p => p.2.1.1) heq
          · exact congrArg (fun p => p.2.1.2) heq
        · funext k
          rcases hcovJ k with rfl | rfl | rfl | rfl
          · exact congrArg (fun p => p.1.2.1) heq
          · exact congrArg (fun p => p.1.2.2) heq
          · exact congrArg (fun p => p.2.2.1) heq
          · exact congrArg (fun p => p.2.2.2) heq
    have hPos_card : Pos.card ≤ 256 := by
      have h1 := Finset.card_le_card (Finset.filter_subset _
        (Finset.univ : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))))
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      norm_num at h1
      exact h1
    calc
      G.card ≤ (Pos.biUnion slice).card := Finset.card_le_card hcover
      _ ≤ ∑ c ∈ Pos, (slice c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Pos, Pairℕ.card * Pairℕ.card := Finset.sum_le_sum hslice_le
      _ = Pos.card * (Pairℕ.card * Pairℕ.card) := by simp [nsmul_eq_mul]
      _ ≤ 256 * (Pairℕ.card * Pairℕ.card) := Nat.mul_le_mul_right _ hPos_card
  refine le_trans (Nat.cast_le.mpr (hbound_G _ ?_)) ?_
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hz14, p₁, p₂, hp₁, hp₂, heval⟩ := hz
    rw [Finset.mem_filter] at hz14
    obtain ⟨hz13, _⟩ := hz14
    rw [Finset.mem_filter] at hz13
    obtain ⟨hz12, _⟩ := hz13
    rw [Finset.mem_filter] at hz12
    obtain ⟨hzT, hweq, _⟩ := hz12
    exact ⟨hzT, hweq, p₁, p₂, hp₁, hp₂, heval⟩
  · push_cast
    have hsq : (Pairℕ.card : ℝ) * (Pairℕ.card : ℝ) ≤
        (C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) ^ 2 := by
      rw [← pow_two]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPair_le 2
    have hM_exp : ((M : ℝ) ^ (ε / 2)) ^ (2 : ℕ) = (M : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      ring
    calc
      (256 : ℝ) * ((Pairℕ.card : ℝ) * (Pairℕ.card : ℝ))
        ≤ 256 * (C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 256 * C₂ ^ 2 * ((M : ℝ) ^ (ε / 2)) ^ (2 : ℕ) * (A.card : ℝ) ^ 4 := by ring
      _ = 256 * C₂ ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by rw [hM_exp]

end GoldbachChildLocalPoly2

theorem Conjectures.Cuts.Task7f8e9af21a4b2d0d31b4f289 : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | (6 : ℕ) ≤ (Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ).card};                   (↑{x15 ∈ x14 | ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 ∧ x17.1 ≠ x17.2 ∧ Polynomial.eval (↑(x15.1 x16.1) : ℤ) x1 + Polynomial.eval (↑(x15.1 x16.2) : ℤ) x1 = Polynomial.eval (↑(x15.2 x17.1) : ℤ) x1 + Polynomial.eval (↑(x15.2 x17.2) : ℤ) x1}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) :=
  GoldbachChildLocalPoly2.prove_local_poly2
