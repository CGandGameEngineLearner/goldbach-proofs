import Mathlib
import Conjectures.ArxivProblems.PeisertLines.Projection

section Weights

open Polynomial Finset

namespace PeisertLines

/-- Divide all multiplicities by the least one. Since the multiplicities divide
a power of `p`, the quotients remain powers of `p`. The same division determines
the size of the support and extracts a Frobenius power of the polynomial. -/
theorem normalize_weights {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (T : Finset K) (n : K → ℕ) (w : K) (q : ℕ) (hT : T.Nonempty)
    (hw : w ≠ 0) (hq : ∃ i : ℕ, q = p ^ i) (hn : ∀ t ∈ T, 2 ≤ n t ∧ n t ∣ q)
    (hsum : ∑ t ∈ T, n t = q + T.card - 1) :
    ∃ (s Q k j : ℕ) (e : K → ℕ) (c : K), s = p ^ j ∧ 2 ≤ s ∧ q = Q * s ∧
      T.card = 1 + s * k ∧ (∃ t ∈ T, n t = s) ∧ (∀ t ∈ T, ∃ i : ℕ, e t = p ^ i) ∧
      (∑ t ∈ T, e t) = Q + k ∧ c ≠ 0 ∧
      C w * (∏ t ∈ T, (X - C t) ^ n t) = (C c * ∏ t ∈ T, (X - C t) ^ e t) ^ s := by
  obtain ⟨r, rfl⟩ := hq
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha, hmin⟩ := T.exists_min_image n hT
  obtain ⟨j, hj, ha'⟩ := (Nat.dvd_prime_pow hp).mp (hn a ha).2
  let s := p ^ j
  let Q := p ^ (r - j)
  let e (t : K) := n t / s
  have hs : 2 ≤ s := (hn a ha).1.trans_eq ha'
  have hs0 : 0 < s := by omega
  have hQ : p ^ r = Q * s := by
    unfold Q s
    rw [← pow_add, Nat.sub_add_cancel hj]
  have he (t : K) (ht : t ∈ T) : n t = e t * s ∧ ∃ i : ℕ, e t = p ^ i := by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hn t ht).2
    have hji : j ≤ i := (pow_le_pow_iff_right₀ hp.one_lt).mp (by
      rw [← ha', ← hi]
      exact hmin t ht)
    have ht' : n t = p ^ (i - j) * s := by
      unfold s
      rw [← pow_add, Nat.sub_add_cancel hji, hi]
    have he' : e t = p ^ (i - j) := by
      unfold e
      rw [ht', Nat.mul_div_cancel _ hs0]
    exact ⟨by rw [he', ← ht'], i - j, he'⟩
  have hcard : 0 < T.card := card_pos.mpr hT
  have hbalance : (∑ t ∈ T, e t) * s + 1 = Q * s + T.card := by
    have h : (∑ t ∈ T, e t) * s = ∑ t ∈ T, n t := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun t ht => (he t ht).1.symm
    rw [h, hsum, Nat.sub_add_cancel (by omega), ← hQ]
  have hle : Q ≤ ∑ t ∈ T, e t := Nat.le_of_mul_le_mul_right (by omega) hs0
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hsize : T.card = 1 + s * k := by
    rw [hk, add_mul, mul_comm k s] at hbalance
    omega
  obtain ⟨c, hc⟩ := (iterateFrobeniusEquiv K p j).surjective w
  change c ^ s = w at hc
  refine ⟨s, Q, k, j, e, c, rfl, hs, hQ, hsize, ⟨a, ha, ha'⟩,
    fun t ht => (he t ht).2, hk, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow hs0.ne'] at hc
    exact hw hc.symm
  · rw [mul_pow, ← map_pow, hc, ← Finset.prod_pow]
    congr 1
    refine prod_congr rfl fun t ht => ?_
    rw [← pow_mul, (he t ht).1]

end PeisertLines

end Weights

section Fold

/-! Folding the direction polynomial on the norm-one elements. -/

namespace PeisertLines
open Polynomial Finset

/-- Divide `P` at degree `Q`. On the given points the factor `t * (t ^ Q) ^ s`
is one, so the two pieces give a polynomial of low degree interpolating `R`. -/
theorem fold {K : Type*} [Field K] {q Q s k : ℕ} (T : Finset K) (P R : K[X])
    (hs : 2 ≤ s) (hQ : 0 < Q) (hq : q = Q * s) (hr : 1 + s * k < q)
    (hT : T.card = q + 1) (hunit : ∀ t ∈ T, t ^ (q + 1) = 1)
    {p : ℕ} [Fact p.Prime] [CharP K p] {j : ℕ} (hp : s = p ^ j)
    (hP : P.natDegree = Q + k) (hR : R.natDegree = 1 + s * k)
    (hf : ∀ t ∈ T, t * (P.eval t) ^ s = R.eval t) :
    ∃ a b : K[X], P = b - X ^ Q * a ∧ R = X * b ^ s - a ^ s ∧
      a.natDegree = k ∧ b.natDegree = k := by
  let a := -(P /ₘ X ^ Q)
  let b := P %ₘ X ^ Q
  have hsplit : P = b - X ^ Q * a := by
    dsimp only [a, b]
    rw [mul_neg, sub_neg_eq_add, modByMonic_add_div]
  have ha : a.natDegree = k := by
    dsimp only [a]
    rw [natDegree_neg, natDegree_divByMonic _ (monic_X_pow Q), natDegree_X_pow, hP,
      Nat.add_sub_cancel_left]
  have hb : b.natDegree < Q := by
    have hx : (X : K[X]) ^ Q ≠ 1 :=
      (monic_X_pow Q).natDegree_pos.mp (by rwa [natDegree_X_pow])
    simpa only [natDegree_X_pow] using natDegree_modByMonic_lt P (monic_X_pow Q) hx
  have hs0 : 0 < s := by omega
  have hsub (x y : K) : (x - y) ^ s = x ^ s - y ^ s := by
    rw [hp, sub_pow_char_pow]
  have hfold : R + a ^ s = X * b ^ s := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T
    · intro t ht
      have ht1 : t * (t ^ Q) ^ s = 1 := by
        rw [← pow_mul, ← hq, ← pow_succ', hunit t ht]
      simp only [eval_add, ← hf t ht, hsplit, eval_sub, eval_mul, eval_pow, eval_X,
        hsub, mul_pow, mul_sub]
      rw [← mul_assoc t ((t ^ Q) ^ s), ht1, one_mul, sub_add_cancel]
    · rw [hT]
      refine max_lt ((natDegree_add_le _ _).trans_lt ?_) (natDegree_mul_le.trans_lt ?_)
      · rw [hR, natDegree_pow, ha]
        omega
      · have hbq := Nat.mul_lt_mul_of_pos_left hb hs0
        rw [Nat.mul_comm s Q, ← hq] at hbq
        rw [natDegree_X, natDegree_pow]
        omega
  -- The leading term of R survives the addition, including when k = 0.
  have hdeg : (X * b ^ s).natDegree = 1 + s * k := by
    rw [← hfold, natDegree_add_eq_left_of_natDegree_lt, hR]
    rw [natDegree_pow, ha, hR]
    omega
  have hb0 : b ^ s ≠ 0 := right_ne_zero_of_mul (ne_zero_of_natDegree_gt
    (show 0 < (X * b ^ s).natDegree by rw [hdeg]; omega))
  rw [natDegree_X_mul hb0, natDegree_pow, Nat.add_comm] at hdeg
  exact ⟨a, b, hsplit, eq_sub_iff_add_eq.mpr hfold, ha,
    Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel hdeg)⟩

end PeisertLines

end Fold

section Correction

open Polynomial Finset

namespace PeisertLines

/-- After removing one copy of each root, restore one copy of each repeated root.
The corrected multiplicities vanish in characteristic `p`. Each restored root
has multiplicity at least `p - 1` in the remaining factor `A`. -/
theorem correction {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (S : Finset K) (e : K → ℕ) (c : K) (hc : c ≠ 0)
    (he : ∀ x ∈ S, ∃ i : ℕ, e x = p ^ i) :
    ∃ A L : K[X], (C c * ∏ x ∈ S, (X - C x) ^ e x) = A * (∏ x ∈ S, (X - C x)) ∧
      A.natDegree + S.card = ∑ x ∈ S, e x ∧ (p - 1) * L.natDegree ≤ A.natDegree ∧
      derivative (A * L) = 0 ∧ L ≠ 0 ∧
      ∀ b : K[X], (∀ x ∈ S, b.eval x ≠ 0) → IsCoprime L b ∧ IsCoprime A b := by
  classical
  let d (x : K) := e x - 1
  let l (x : K) := if e x = 1 then 0 else 1
  let P (m : K → ℕ) := ∏ x ∈ S, (X - C x) ^ m x
  have hm (x : K) (hx : x ∈ S) :
      d x + 1 = e x ∧ (p - 1) * l x ≤ d x ∧ ((d x + l x : ℕ) : K) = 0 := by
    obtain ⟨i, hi⟩ := he x hx
    dsimp only [d, l]
    rw [hi]
    cases i with
    | zero => simp
    | succ i =>
      have hp := (Fact.out : p.Prime).one_lt
      have hle : p ≤ p ^ (i + 1) := le_self_pow₀ hp.le (Nat.succ_ne_zero i)
      have hlt := hp.trans_le hle
      rw [ite_eq_right hlt.ne', Nat.sub_add_cancel hlt.le, mul_one]
      exact ⟨rfl, Nat.sub_le_sub_right hle 1,
        by rw [pow_succ, Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero]⟩
  have hdeg (m : K → ℕ) : (P m).natDegree = ∑ x ∈ S, m x := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow _)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  refine ⟨C c * P d, P l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold P
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun x hx => ?_
    rw [← pow_succ, (hm x hx).1]
  · rw [natDegree_C_mul hc, hdeg]
    have h : ∑ x ∈ S, (d x + 1) = ∑ x ∈ S, e x := sum_congr rfl fun x hx => (hm x hx).1
    simpa [sum_add_distrib] using h
  · rw [natDegree_C_mul hc, hdeg, hdeg, Finset.mul_sum]
    exact sum_le_sum fun x hx => (hm x hx).2.1
  · unfold P
    rw [mul_assoc, ← prod_mul_distrib, derivative_C_mul, derivative_prod_finset]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun x hx => ?_)
    rw [← pow_add, derivative_X_sub_C_pow, (hm x hx).2.2, map_zero, zero_mul, mul_zero]
  · exact prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (X_sub_C_ne_zero x)
  · intro b hb
    have hcop (m : K → ℕ) : IsCoprime (P m) b := by
      refine IsCoprime.prod_left fun x hx => ?_
      exact ((irreducible_X_sub_C x).coprime_pow_of_not_dvd (m x)
        (fun h => hb x hx (dvd_iff_isRoot.mp h))).symm
    exact ⟨hcop l, (isCoprime_mul_unit_left_left (hc.isUnit.map C) _ _).mpr (hcop d)⟩

end PeisertLines

end Correction

section Frame

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]


variable {q p : ℕ} {S T D : Finset K}

/-- The two pieces of the folded polynomial and its two multiplicity factors. -/
structure Frame (D : Finset K) (p q : ℕ) where
  s : ℕ
  Q : ℕ
  k : ℕ
  j : ℕ
  a : K[X]
  b : K[X]
  A : K[X]
  L : K[X]
  scale : q = Q * s
  hs : 2 ≤ s
  hQ : 2 ≤ Q
  power : s = p ^ j
  divides : p ∣ s
  cofactor : p ∣ Q
  small : Q ≤ s * k
  size : D.card = 1 + s * k
  excess : A.natDegree + (1 + s * k) = Q + k
  bound : (p - 1) * L.natDegree ≤ A.natDegree
  degree_a : a.natDegree = k
  degree_b : b.natDegree = k
  ha0 : a.eval 0 ≠ 0
  hb0 : b.eval 0 ≠ 0
  hA0 : A.eval 0 ≠ 0
  hL0 : L.eval 0 ≠ 0
  coprime : IsCoprime a b
  primeL : IsCoprime L b
  flat : derivative (A * L) = 0
  support : imagePoly D id = X * b ^ s - a ^ s
  polynomial : b - X ^ Q * a = A * imagePoly D id
  good : ∀ t ∈ D, b.eval t ≠ 0

private theorem origin {B : K[X]} (h : IsCoprime B X) : B.eval 0 ≠ 0 := by
  obtain ⟨u,v,h⟩ := h
  intro he
  have H := congrArg (eval 0) h
  simp [he] at H

private theorem no_common {a b : K[X]} {s : ℕ} (hs : 2 ≤ s)
    (hr : imagePoly D id = X * b ^ s - a ^ s) (hg : ∀ t ∈ D, b.eval t ≠ 0) :
    IsCoprime a b := by
  have h : IsCoprime (imagePoly D id) b := by
    refine IsCoprime.prod_left fun t ht => ?_
    exact (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr
      (fun hd => hg t ht (dvd_iff_isRoot.mp hd))
  obtain ⟨u,v,h⟩ := h
  rw [hr, show s = s - 1 + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm,
    pow_succ, pow_succ] at h
  refine ⟨-u * a^(s-1), v + u * X * b^(s-1), ?_⟩
  linear_combination h

private theorem regular {a b : K[X]} {s : ℕ} (hsn : 2 ≤ s) (hs : (s : K) = 0)
    (hr : imagePoly D id = X * b ^ s - a ^ s) : ∀ t ∈ D, b.eval t ≠ 0 := by
  intro t ht
  have h : (derivative (imagePoly D id)).eval t ≠ 0 := imagePoly_simple ht (Set.injOn_id _)
  rw [hr, derivative_sub, derivative_mul, derivative_pow, derivative_pow, hs] at h
  simp only [derivative_X, map_zero, zero_mul, mul_zero, one_mul, add_zero, sub_zero,
    eval_pow] at h
  exact fun he => h (by rw [he, zero_pow (by omega : s ≠ 0)])

private theorem prime_factor [Fact p.Prime] (hq : ∃ n : ℕ, q = p ^ n) {z : ℕ}
    (hz : 2 ≤ z) (hd : z ∣ q) : p ∣ z := by
  obtain ⟨i,rfl⟩ := hq
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  exact dvd_pow_self _ (by intro h; rw [h, pow_zero] at hz; omega)

/-- A small nontrivial direction set supplies a folded identity of low degree. -/
theorem Plane.frame [Fintype K] [Fact p.Prime] [CharP K p] (B : Plane q S T D)
    (hp : ∃ n : ℕ, q = p ^ n) : Nonempty (Frame D p q) := by
  have hq := B.positive
  have hcard := B.marks
  have hr := B.rich
  have hf := B.few
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨s,Q,k,j,e,c,hpow,hs,hqs,hsize,⟨t,ht,hnt⟩,he,hsum,hc,hpol⟩ :=
    normalize_weights D (population q S x) (weight S x) q (card_pos.mp (by omega))
      (weight_ne _ _) hp (fun _ => B.weights hx) (B.mass hx)
  have hocc := B.occupied hx t
  rw [hnt] at hocc
  have ht' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) (hqs.symm.trans hocc)
  have hbound : Q ≤ s * k := by
    have := B.fewer ht
    omega
  have hQ : 2 ≤ Q := by
    have hk : 1 ≤ k := by
      by_contra! h
      rw [show k = 0 by omega, mul_zero, add_zero] at hsize
      omega
    have hs' : s ≤ s * k := by simpa using Nat.mul_le_mul_left s hk
    by_contra! h
    have hlt := Nat.mul_le_mul_right s (show Q ≤ 1 by omega)
    rw [one_mul, ← hqs] at hlt
    omega
  have hps := prime_factor hp hs (show s ∣ q from ⟨Q, hqs.trans (mul_comm _ _)⟩)
  have hpQ := prime_factor hp hQ (show Q ∣ q from ⟨s, hqs⟩)
  let P : K[X] := C c * ∏ z ∈ D, (X - C z) ^ e z
  have hdeg : P.natDegree = Q + k := by
    unfold P
    rw [natDegree_C_mul hc, natDegree_prod_of_monic _ _ (fun z _ => (monic_X_sub_C z).pow _)]
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hsum
  have hrel : radial q S x * imagePoly D id = P ^ s := (B.multiply hx).trans hpol
  have hpoint (u : K) (hu : u ∈ T) : u * (P.eval u) ^ s = (imagePoly D id).eval u := by
    rw [← eval_pow, ← hrel]
    exact B.multiply_eval hx hu
  obtain ⟨a,b,hpr,hsup,ha,hb⟩ := fold T P (imagePoly D id) hs (by omega) hqs
    (by omega) B.size B.unit hpow hdeg ((imagePoly_degree _ _).trans hsize) hpoint
  obtain ⟨A,L,hP,hA,hL,hder,_,hprime⟩ := correction D e c hc he
  have hpoly : b - X ^ Q * a = A * imagePoly D id := hpr.symm.trans hP
  have hg := regular hs ((CharP.cast_eq_zero_iff K p s).mpr hps) hsup
  have hn (z : K) (hz : z ∈ D) : z ≠ 0 := B.nonzero (B.sub hz)
  obtain ⟨hl,ha'⟩ := hprime X fun z hz => by rw [eval_X]; exact hn z hz
  have hA0 := origin ha'
  have hR0 : (imagePoly D id).eval 0 ≠ 0 := by
    rw [imagePoly, eval_prod]
    exact prod_ne_zero_iff.mpr fun z hz => by simp [hn z hz]
  have ha0 : a.eval 0 ≠ 0 := by
    intro hz
    apply hR0
    simp [hsup, hz, show s ≠ 0 by omega]
  have hb0 : b.eval 0 ≠ 0 := by
    have h := congrArg (eval 0) hpoly
    simp only [eval_sub, eval_mul, eval_pow, eval_X, zero_pow (by omega : Q ≠ 0),
      zero_mul, sub_zero] at h
    exact h.symm ▸ mul_ne_zero hA0 hR0
  rw [hsize, hsum] at hA
  exact ⟨⟨s, Q, k, j, a, b, A, L, hqs, hs, hQ, hpow, hps, hpQ, hbound, hsize,
    hA, hL, ha, hb, ha0, hb0, hA0, origin hl, no_common hs hsup hg, (hprime b hg).1,
    hder, hsup, hpoly, hg⟩⟩

end PeisertLines

end

end Frame

section Pair

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]


variable {q p d m : ℕ} {D : Finset K}

/-- Compare the rational function of a folded direction set with a rescaling.
Even a single ratio can occur in only a bounded number of ordered pairs. -/
theorem Frame.overlap (F : Frame D p q) (ξ : K) (hξ : ξ ^ (q+1) = 1) (hne : ξ ≠ 1) :
    (D.filter fun t => ξ * t ∈ D).card ≤ 2 * F.k := by
  have hQ : ξ ^ F.Q ≠ 1 := by
    intro h
    rw [F.scale, pow_succ, pow_mul, h, one_pow, one_mul] at hξ
    exact hne hξ
  let U := C ξ * X
  let P := C (ξ ^ F.Q) * F.a.comp U * F.b - F.a * F.b.comp U
  have h0 : P.eval 0 ≠ 0 := by
    simp only [P, U, eval_sub, eval_mul, eval_comp, eval_C, eval_X, mul_zero]
    rw [mul_assoc, ← sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hQ) (mul_ne_zero F.ha0 F.hb0)
  have hdeg : P.natDegree ≤ 2 * F.k := by
    have hu : U.natDegree ≤ 1 := natDegree_C_mul_le _ _ |>.trans (natDegree_X.le)
    have h (f : K[X]) (hf : f.natDegree = F.k) : (f.comp U).natDegree ≤ F.k := by
      rw [natDegree_comp, hf]
      simpa using Nat.mul_le_mul_left F.k hu
    rw [two_mul]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (h _ F.degree_a)) F.degree_b.le)
      (natDegree_mul_le_of_le F.degree_a.le (h _ F.degree_b)))
  have hpair (t : K) (ht : t ∈ D) : F.b.eval t = t ^ F.Q * F.a.eval t := by
    have hR : (imagePoly D id).eval t = 0 := imagePoly_zero ht id
    have h := congrArg (eval t) F.polynomial
    rwa [eval_sub, eval_mul, eval_pow, eval_X, eval_mul, hR, mul_zero, sub_eq_zero] at h
  by_contra! hlt
  have hp : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ _ (hdeg.trans_lt hlt)
    intro t ht
    obtain ⟨ht,hu⟩ := mem_filter.mp ht
    simp only [P, U, eval_sub, eval_mul, eval_C, eval_comp, eval_X, hpair t ht, hpair _ hu,
      mul_pow]
    ring
  exact h0 (by rw [hp, eval_zero])

end PeisertLines

end

end Pair
