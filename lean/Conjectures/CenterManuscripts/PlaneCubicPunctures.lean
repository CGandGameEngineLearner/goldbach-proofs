import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Computability.Partrec
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import Conjectures.CenterManuscripts.HilbertSingularDecision.Part1
import Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization
import Conjectures.CenterManuscripts.PlaneSubstitutionDegree
import Conjectures.CenterManuscripts.SparsePlaneEquality

noncomputable section
namespace CubicPunctureProof

-- Over the fraction field both cubic transformations preserve absence of roots.
section
open Polynomial
variable {R : Type} [CommRing R]

def cub (a b c d : R) : R[X] := C a * X^3 + C b * X^2 + C c * X + C d

lemma cub3 (a b c d : R) : (cub a b c d).coeff 3 = a := by
  simp [cub, coeff_C_mul, coeff_X_pow]

lemma cub1 (a b c d : R) : (cub a b c d).coeff 1 = c := by
  simp [cub, coeff_C_mul, coeff_X_pow, coeff_C]

lemma cub0 (a b c d : R) : (cub a b c d).coeff 0 = d := by
  simp [cub, coeff_X_pow, coeff_X, coeff_C]

lemma cubDeg {a : R} (ha : a ≠ 0) (b c d : R) : (cub a b c d).natDegree = 3 := by
  exact natDegree_cubic ha

lemma cubM (b c d : R) : (cub 1 b c d).Monic := by
  nontriviality R
  unfold Monic leadingCoeff
  rw [cubDeg one_ne_zero, cub3]

lemma cubMap {S : Type} [CommRing S] (f : R →+* S) (a b c d : R) :
    (cub a b c d).map f = cub (f a) (f b) (f c) (f d) := by
  simp [cub]

lemma cubEval (a b c d x : R) :
    (cub a b c d).eval x = a*x^3 + b*x^2 + c*x + d := by simp [cub]

lemma cubShift (a b c d x : R) :
    taylorEquiv x (cub a b c d) =
      cub a (3*a*x + b) (3*a*x^2 + 2*b*x + c) (a*x^3+b*x^2+c*x+d) := by
  change taylor x _ = _
  simp only [taylor_apply, cub, mul_comp, pow_comp, X_comp, C_comp,
    map_add, map_mul, map_pow, map_ofNat]
  ring

variable {F : Type} [Field F]

lemma transfer {j k d h a b c e : F[X]}
    (hf : Irreducible (cub 1 j k (d*h))) (ha : a ≠ 0)
    (hp : (cub a b c e).IsPrimitive)
    (go : ∀ (i : F[X] →+* FractionRing F[X]), Function.Injective i →
      ∀ x, i a*x^3 + i b*x^2 + i c*x + i e = 0 →
      ∃ y, y^3 + i j*y^2 + i k*y + i d*i h = 0) :
    Irreducible (cub a b c e) := by
  let i := algebraMap F[X] (FractionRing F[X])
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have ho := (Monic.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing F[X]) (cubM j k (d*h))).mp hf
  rw [cubMap, map_one] at ho
  apply (hp.irreducible_iff_irreducible_map_fraction_map (K := FractionRing F[X])).mpr
  rw [cubMap]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubDeg (show i a ≠ 0 from (map_ne_zero_iff i hi).mpr ha)]
    decide
  intro x hx
  rw [IsRoot, cubEval] at hx
  obtain ⟨y,hy⟩ := go i hi x hx
  apply ho.not_isRoot_of_natDegree_ne_one (by rw [cubDeg one_ne_zero]; decide) (x := y)
  rw [IsRoot, cubEval, one_mul, map_mul]
  exact hy

lemma paramIrred {j k d h : F[X]}
    (hf : Irreducible (cub 1 j k (d*h))) (hd : d ≠ 0) (hdk : IsCoprime d k) :
    Irreducible (cub (d^2) (j*d) k h) := by
  apply transfer hf (pow_ne_zero 2 hd)
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    exact (show IsCoprime (d^2) k from hdk.pow_left).isUnit_of_dvd' (by simpa only [cub3] using hr 3)
      (by simpa only [cub1] using hr 1)
  intro i _ x hx
  refine ⟨i d*x, ?_⟩
  rw [map_pow, map_mul] at hx
  linear_combination i d * hx

lemma recipIrred {j k d h : F[X]}
    (hf : Irreducible (cub 1 j k (d*h))) (hd : d ≠ 0) (hh : h ≠ 0)
    (hdh : IsCoprime d h) :
    Irreducible (cub d (-k) (j*h) (-(h^2))) := by
  apply transfer hf hd
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    exact (show IsCoprime d (h^2) from hdh.pow_right).isUnit_of_dvd' (by simpa only [cub3] using hr 3)
      (by simpa only [cub0, dvd_neg] using hr 0)
  intro i hi x hx
  simp only [map_neg, map_mul, map_pow] at hx
  have hn := (map_ne_zero_iff i hi).mpr hh
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [hn] at hx
  refine ⟨-i h / x, ?_⟩
  field_simp
  linear_combination i h * hx

end

-- Use the parameter as coefficient variable and specialize away from every rational collision.
section
open Polynomial
lemma swapCoeff (p : ℚ[X][X]) (n m : ℕ) :
    ((Bivariate.swap p).coeff n).coeff m = (p.coeff m).coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q h g => simp only [map_add, coeff_add, h, g]
  | monomial i a =>
    induction a using Polynomial.induction_on' with
    | add p q h g => simp only [map_add, coeff_add] at *; rw [h,g]
    | monomial j r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : i = m <;> by_cases hj : j = n <;> simp [coeff_monomial, hi, hj]

lemma chooseParam {j k d h : ℚ[X]}
    (hf : Irreducible (cub 1 j k (d*h))) (hd : 0 < d.natDegree) (hdk : IsCoprime d k) :
    ∃ r : ℚ, ∀ x : ℚ, ((cub (d^2) (j*d) k h).eval (C r)).eval x ≠ 0 := by
  let p := cub (d^2) (j*d) k h
  let q := Bivariate.swap p
  have hi : Irreducible q := (paramIrred hf (ne_zero_of_natDegree_gt hd) hdk).map Bivariate.swap
  have hn : 2 ≤ q.natDegree := by
    have h2 := pow_ne_zero 2 (ne_zero_of_natDegree_gt hd)
    have e : q.coeff (d^2).natDegree ≠ 0 := by
      intro he
      have g := swapCoeff p (d^2).natDegree 3
      change (q.coeff _).coeff 3 = ((cub (d^2) (j*d) k h).coeff 3).coeff (d^2).natDegree at g
      rw [he, coeff_zero, cub3, coeff_natDegree] at g
      exact leadingCoeff_ne_zero.mpr h2 g.symm
    refine le_trans ?_ (le_natDegree_of_ne_zero e)
    rw [natDegree_pow]
    omega
  let E := (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).symm
  have hi' : Irreducible (q.map E.toRingHom) := hi.map (mapEquiv E.toRingEquiv)
  obtain ⟨v,_,_,_,hv⟩ := Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization
    1 _ 1 hi' (by rw [natDegree_map_eq_of_injective E.injective]; exact hn) one_ne_zero
  have he : (MvPolynomial.eval v).comp E.toRingHom = evalRingHom (v default) := by
    apply RingHom.ext
    intro t
    exact MvPolynomial.eval₂_uniqueAlgEquiv_symm (R := ℚ) (σ := Fin 1)
      (f := t) (φ := RingHom.id ℚ) (a := v)
  change ∀ x : ℚ, ((q.map E.toRingHom).map (MvPolynomial.eval v)).eval x ≠ 0 at hv
  rw [Polynomial.map_map, he] at hv
  refine ⟨v default, ?_⟩
  have iden : q.map (evalRingHom (v default)) = p.eval (C (v default)) := by
    have eq : (evalRingHom (v default)).comp (C : ℚ →+* ℚ[X]) = RingHom.id ℚ := by
      exact Subsingleton.elim _ _
    simp only [q, p, cub, map_add, map_mul, map_pow, Bivariate.swap_C, Bivariate.swap_Y,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_map, eq, Polynomial.map_id, coe_evalRingHom, eval_X, eval_add,
      eval_mul, eval_pow, eval_C]
  rw [iden] at hv
  exact hv

end

section
open Polynomial HilbertSingularDecisionAux
abbrev MP (R : Type) [CommSemiring R] := MvPolynomial (Fin 2) R
abbrev bv := Bivariate.equivMvPolynomial ℚ
abbrev inc := bv.toRingHom.comp (C : ℚ[X] →+* ℚ[X][X])
lemma coeB (p : ℚ[X][X]) (i j : ℕ) :
    (bv p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q h g => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, g]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q h g => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at *; rw [h,g]
    | monomial m r =>
      rw [show bv (monomial n (monomial m r)) =
        MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 n) r by
        simp only [bv, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
          Bivariate.equivMvPolynomial_X, MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, zero_add, mul_one]]
      simp only [MvPolynomial.coeff_monomial, single0_add_single1_eq_iff]
      by_cases hi : m = i <;> by_cases hj : n = j <;>
        simp [coeff_monomial, hi, hj]

lemma box (p : ℚ[X][X]) (j : ℕ) (h : p.coeff j ≠ 0) :
    (p.coeff j).natDegree + j ≤ (bv p).totalDegree := by
  have hm := MvPolynomial.le_totalDegree (p := bv p)
    (MvPolynomial.mem_support_iff.mpr (by rw [coeB p (p.coeff j).natDegree j, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h))
  rw [fin2_finsupp_sum] at hm
  simpa using hm

lemma incDeg (p : ℚ[X]) : (inc p).totalDegree = p.natDegree := by
  refine le_antisymm ?_ ?_
  · change (bv (C p)).totalDegree ≤ _
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro m hm
    rw [fin2_finsupp_sum]
    rw [MvPolynomial.mem_support_iff, fin2_finsupp_eq m, coeB, coeff_C] at hm
    split at hm
    next e => simpa [e] using le_natDegree_of_ne_zero hm
    next => simp at hm
  · by_cases hp : p = 0
    · simp [hp]
    simpa [inc] using box (C p) 0 (by simpa using hp)

lemma asCub (p : ℚ[X][X]) (hp : (bv p).totalDegree ≤ 3) :
    p = cub (C ((p.coeff 3).coeff 0)) (p.coeff 2) (p.coeff 1) (p.coeff 0) ∧
    (p.coeff 2).natDegree ≤ 1 ∧ (p.coeff 1).natDegree ≤ 2 ∧ (p.coeff 0).natDegree ≤ 3 := by
  have h (i : ℕ) : (p.coeff i).natDegree ≤ 3 - i := by
    by_cases hi : p.coeff i = 0
    · simp [hi]
    have := (box p i hi).trans hp
    omega
  have hd : p.natDegree < 4 := by
    by_cases he : p = 0
    · simp [he]
    have := (box p _ (show p.coeff p.natDegree ≠ 0 by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr he)).trans hp
    omega
  refine ⟨?_, h 2, h 1, h 0⟩
  rw [← eq_C_of_natDegree_le_zero (show (p.coeff 3).natDegree ≤ 0 from h 3)]
  conv => lhs; rw [p.as_sum_range_C_mul_X_pow' hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cub]
  ring

end

-- Multiplication by D t - S - (A + P)y - y² in the basis 1, y, y².
section
open Polynomial

def detForm {R : Type} [CommRing R] (T A B C P : R) :=
  T*((T+B)*(T+B+P*A) + P*(C+P*B)) -
    C*((-A-P)*(T+B+P*A) + (C+P*B)) +
    P*C*((-A-P)*(-P)+(T+B))

set_option maxHeartbeats 1200000 in
lemma normForm {R : Type} [CommRing R] (A B C P D H U S t : R)
    (hh : P^3 + A*P^2 + B*P + C = D*H)
    (hs : P^2+A*P+B = D*U+S) :
    D^2 * (D*(t+U)^3 + (-(3*P^2+2*A*P+B))*(t+U)^2 +
      ((3*P+A)*H)*(t+U) + -(H^2)) = detForm (D*t-S) A B C P := by
  rw [show C = D*H - (P^3 + A*P^2+B*P) by linear_combination hh,
      show S = P^2+A*P+B-D*U by linear_combination -hs]
  unfold detForm
  ring

open MvPolynomial in
lemma detBound (k : ℕ) (hk : 1 ≤ k) (A B C P T : MP ℚ)
    (ha : A.totalDegree ≤ 1) (hb : B.totalDegree ≤ 2) (hc : C.totalDegree ≤ 3)
    (hp : P.totalDegree ≤ k) (ht : T.totalDegree ≤ k+1) :
    (detForm T A B C P).totalDegree ≤ 3*k + 3 := by
  have h1 := totalDegree_add T B
  have h2 := totalDegree_add (T+B) (P*A)
  have h3 := totalDegree_add C (P*B)
  have h4 := totalDegree_sub (-A) P
  rw [totalDegree_neg] at h4
  have h5 := totalDegree_mul P A
  have h6 := totalDegree_mul P B
  have h7 : (T+B).totalDegree ≤ k+1 := by omega
  have h8 : (T+B+P*A).totalDegree ≤ k+1 := by omega
  have h9 : (C+P*B).totalDegree ≤ k+2 := by omega
  have h10 : (-A-P).totalDegree ≤ k := by omega
  clear h1 h2 h3 h4 h5 h6
  unfold detForm
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans (le_trans (Nat.add_le_add ht
      ((totalDegree_add _ _).trans (max_le_max
        ((totalDegree_mul _ _).trans (Nat.add_le_add h7 h8))
        ((totalDegree_mul _ _).trans (Nat.add_le_add hp h9))))) ?_)
    omega
  · refine (totalDegree_mul _ _).trans (le_trans (Nat.add_le_add hc
      ((totalDegree_add _ _).trans (max_le_max
        ((totalDegree_mul _ _).trans (Nat.add_le_add h10 h8)) h9))) ?_)
    omega
  · have hn : (-P).totalDegree ≤ k := by rwa [totalDegree_neg]
    refine (totalDegree_mul _ _).trans (le_trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add hp hc))
      ((totalDegree_add _ _).trans (max_le_max
        ((totalDegree_mul _ _).trans (Nat.add_le_add h10 hn)) h7))) ?_)
    omega

end

-- The shift by U keeps the total degree small. The leading vertical coefficient is D.
section
open Polynomial

def inputForm (j k d h p : ℚ[X]) : MP ℚ :=
  let z : MP ℚ := MvPolynomial.X 1 - inc p
  z^3 + inc j*z^2 + inc k*z + inc d*inc h

def outputForm (j k d h u : ℚ[X]) : MP ℚ :=
  let w : MP ℚ := MvPolynomial.X 1 + inc u
  inc d*w^3 + (-inc k)*w^2 + (inc j*inc h)*w + -(inc h^2)

lemma toInput (j k d h p : ℚ[X]) :
    bv (taylorEquiv (-p) (cub 1 j k (d*h))) = inputForm j k d h p := by
  change bv (taylor (-p) _) = _
  simp [taylor_apply, cub, inputForm, inc, bv, sub_eq_add_neg]

lemma toOutput (j k d h u : ℚ[X]) :
    bv (taylorEquiv u (cub d (-k) (j*h) (-(h^2)))) = outputForm j k d h u := by
  change bv (taylor u _) = _
  simp [taylor_apply, cub, outputForm, inc, bv]

lemma outDegree (a b c p d h u s : ℚ[X]) (hd : 1 ≤ d.natDegree)
    (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 2) (hc : c.natDegree ≤ 3)
    (hp : p.natDegree ≤ d.natDegree) (hs : s.natDegree ≤ d.natDegree)
    (hh : p^3 + a*p^2 + b*p + c = d*h)
    (hr : p^2+a*p+b = d*u+s) :
    (outputForm (3*p+a) (3*p^2+2*a*p+b) d h u).totalDegree = 3 + d.natDegree := by
  have dn := ne_zero_of_natDegree_gt hd
  let j := 3*p+a
  let k := 3*p^2+2*a*p+b
  let q := outputForm j k d h u
  have low : d.natDegree + 3 ≤ q.totalDegree := by
    unfold q
    rw [← toOutput, cubShift]
    simpa only [cub3] using box (cub d (3*d*u + -k)
      (3*d*u^2+2*(-k)*u+j*h) (d*u^3 + -k*u^2+j*h*u+ -(h^2))) 3 (by rwa [cub3])
  have zq : q ≠ 0 := by
    intro he
    rw [he, MvPolynomial.totalDegree_zero] at low
    omega
  have zd : inc d ≠ 0 := by
    intro he
    have := incDeg d
    rw [he, MvPolynomial.totalDegree_zero] at this
    omega
  let t : MP ℚ := MvPolynomial.X 1
  have ht : (inc d*t-inc s).totalDegree ≤ d.natDegree+1 := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    refine max_le ((MvPolynomial.totalDegree_mul _ _).trans ?_) ?_
    · rw [incDeg, show t.totalDegree = 1 from MvPolynomial.totalDegree_X _]
    rw [incDeg]
    omega
  have g := detBound d.natDegree hd (inc a) (inc b) (inc c) (inc p) _
    (by rwa [incDeg]) (by rwa [incDeg]) (by rwa [incDeg]) (by rwa [incDeg]) ht
  have hx : inc d ^ 2 * q = detForm (inc d*t-inc s) (inc a) (inc b) (inc c) (inc p) := by
    unfold q outputForm j k
    simp only [map_add, map_mul, map_pow, map_ofNat]
    exact normForm (inc a) (inc b) (inc c) (inc p) (inc d) (inc h) (inc u) (inc s) t (by simpa only [map_add, map_mul, map_pow] using congrArg inc hh) (by simpa only [map_add, map_mul, map_pow] using congrArg inc hr)
  rw [← hx, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero 2 zd) zq, pow_two,
    MvPolynomial.totalDegree_mul_of_isDomain zd zd, incDeg] at g
  change q.totalDegree = _
  omega

end

section
open HilbertSingularDecisionAux
open Polynomial
def traceLine (p : MP ℚ) : ℚ[X][X] :=
  MvPolynomial.aeval ![C X * X, X] p

lemma traceCoeff (p : MP ℚ) (m : Fin 2 →₀ ℕ) :
    ((traceLine p).coeff (m 0 + m 1)).coeff (m 0) = p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | add f g h k =>
    unfold traceLine at *
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, k]
  | monomial n a =>
    have he : n = m ↔ n 0 = m 0 ∧ n 1 = m 1 := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      rintro ⟨h,k⟩
      exact (fin2_finsupp_eq n).trans (by rw [h,k]; exact (fin2_finsupp_eq m).symm)
    rw [MvPolynomial.coeff_monomial, traceLine, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    change ((C (C a) * ((C X * X) ^ n 0 * X ^ n 1) : ℚ[X][X]).coeff (m 0 + m 1)).coeff (m 0) = _
    rw [mul_pow, mul_assoc, ← pow_add, ← mul_assoc, ← map_pow, ← map_mul,
      coeff_C_mul_X_pow]
    simp only [he]
    split
    · rw [coeff_C_mul_X_pow]
      split <;> split <;> first | rfl | exfalso; omega
    · rw [coeff_zero]
      split <;> first | rfl | exfalso; omega

lemma traceNe (p : MP ℚ) (hp : p.totalDegree = 3) : (traceLine p).coeff 3 ≠ 0 := by
  intro hz
  have ht : p.totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro m hm
    have h := MvPolynomial.le_totalDegree hm
    rw [fin2_finsupp_sum, hp] at h
    rw [fin2_finsupp_sum]
    by_contra! hh
    have e := traceCoeff p m
    rw [show m 0 + m 1 = 3 by omega, hz, coeff_zero] at e
    exact MvPolynomial.mem_support_iff.mp hm e.symm
  omega

def shear {R : Type} [CommRing R] (a : R) : MP R →ₐ[R] MP R :=
  MvPolynomial.bind₁ ![MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1, MvPolynomial.X 1]

lemma shearCancel {R : Type} [CommRing R] (a : R) (p : MP R) :
    shear (-a) (shear a p) = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [shear]
  | add f g h k => rw [map_add, map_add,h,k]
  | mul_X f i h =>
    rw [map_mul,map_mul,h]
    fin_cases i <;> simp [shear]

def tilt {R : Type} [CommRing R] (a : R) : MP R ≃ₐ[R] MP R :=
  AlgEquiv.ofAlgHom (shear a) (shear (-a))
    (AlgHom.ext (fun p => by simpa using shearCancel (-a) p))
    (AlgHom.ext (shearCancel a))

lemma shearDeg (a : ℚ) (p : MP ℚ) : (shear a p).totalDegree ≤ p.totalDegree := by
  apply le_trans (Conjectures.CenterManuscripts.PlaneSubstitutionDegree p _ 1 ?_) (by simp)
  intro i
  fin_cases i
  · apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
  · simp

lemma leadingShear (p : MP ℚ) (a : ℚ) :
    (((bv.symm (shear a p)).coeff 3).eval 0) = ((traceLine p).coeff 3).eval a := by
  have e : (bv.symm (shear a p)).map (evalRingHom 0) =
      (traceLine p).map (evalRingHom a) := by
    unfold traceLine
    induction p using MvPolynomial.induction_on with
    | C r => simp [shear,bv,algebraMap_eq]
    | add f g h k => simp only [map_add, Polynomial.map_add,h,k]
    | mul_X f i h =>
      simp only [map_mul, Polynomial.map_mul, h]
      fin_cases i <;> simp [shear,bv]
  simpa only [coeff_map, coe_evalRingHom] using congrArg (fun t : ℚ[X] => t.coeff 3) e

end

-- Regularity means that some first order displacement leaves the curve.
section
open MvPolynomial HilbertSingularDecisionAux TrivSqZeroExt
abbrev L := List (ℤ × ℕ × ℕ)
abbrev Pt := ℚ × ℚ
abbrev AlgQ := AlgebraicClosure ℚ
abbrev Dual := DualNumber ℚ
abbrev QP := MvPolynomial (Fin 2) ℚ
abbrev rat (l : L) : QP := MvPolynomial.map (Int.castRingHom ℚ) (poly l)
abbrev liftQ := MvPolynomial.map (algebraMap ℚ AlgQ) (σ := Fin 2)
def Z (l : L) : Set Pt := {v | aeval ![v.1,v.2] (poly l) = 0}
def Bad (l : L) (v : Pt) := v ∈ Z l ∧ ∀ i : Fin 2,
  aeval ![v.1,v.2] (pderiv i (poly l)) = 0
def Abs (l : L) := Irreducible (MvPolynomial.map (Int.castRingHom AlgQ) (poly l))
def Reg (p : QP) := ∀ x y : ℚ, (∀ u v : Dual, u.fst = x → v.fst = y →
  aeval ![u,v] p = 0) → False

lemma absRat (l : L) : Abs l ↔ Irreducible (liftQ (rat l)) := by
  unfold Abs liftQ rat
  rw [MvPolynomial.map_map, show (algebraMap ℚ AlgQ).comp (Int.castRingHom ℚ) =
    Int.castRingHom AlgQ from Subsingleton.elim _ _]

lemma ratEv {R : Type} [CommRing R] [Algebra ℚ R] (l : L) (x y : R) :
    aeval ![x,y] (rat l) = aeval ![x,y] (poly l) := by
  rw [rat, aeval_eq_eval₂Hom, eval₂Hom_map_hom, aeval_eq_eval₂Hom,
    show (algebraMap ℚ R).comp (Int.castRingHom ℚ) = algebraMap ℤ R from Subsingleton.elim _ _]

lemma jet (p : QP) (u v : Dual) :
    (aeval ![u,v] p).fst = aeval ![u.fst,v.fst] p ∧
    (aeval ![u,v] p).snd = aeval ![u.fst,v.fst] (pderiv 0 p) * u.snd +
      aeval ![u.fst,v.fst] (pderiv 1 p) * v.snd := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq_inl]
  | add p q hp hq =>
    simp only [map_add, fst_add, snd_add, hp.1, hp.2, hq.1, hq.2, true_and]
    ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [pderiv_X, hp.1, hp.2] <;> ring

lemma jetZero (f : QP) (x y : ℚ)
    (h : ∀ u v : Dual, u.fst = x → v.fst = y → aeval ![u,v] f = 0) :
    aeval ![x,y] f = 0 ∧ ∀ i : Fin 2, aeval ![x,y] (pderiv i f) = 0 := by
  have e (a b : ℚ) : aeval ![x,y] f = 0 ∧
      aeval ![x,y] (pderiv 0 f)*a + aeval ![x,y] (pderiv 1 f)*b = 0 := by
    let u : Dual := (x,a)
    let v : Dual := (y,b)
    have J := jet f u v
    rw [h u v rfl rfl, fst_zero, snd_zero] at J
    exact ⟨J.1.symm,J.2.symm⟩
  refine ⟨(e 0 0).1, ?_⟩
  rw [Fin.forall_fin_two]
  constructor
  · simpa only [mul_one,mul_zero,add_zero] using (e 1 0).2
  · simpa only [mul_one,mul_zero,zero_add] using (e 0 1).2

lemma regIff (f : QP) : Reg f ↔ ∀ v : Pt, ¬(aeval ![v.1,v.2] f = 0 ∧
    ∀ i : Fin 2, aeval ![v.1,v.2] (pderiv i f) = 0) := by
  constructor
  · intro hr p hp
    apply hr p.1 p.2
    intro u v hu hv
    obtain ⟨ha,hb⟩ := jet f u v
    apply TrivSqZeroExt.ext
    · rw [ha, hu, hv, hp.1, fst_zero]
    · rw [hb, hu, hv, hp.2, hp.2, zero_mul, zero_mul, add_zero, snd_zero]
  exact fun hr x y h => hr (x,y) (jetZero f x y h)

lemma regRat (l : L) : Reg (rat l) ↔ ∀ v, ¬ Bad l v := by
  have d (x y : ℚ) (i : Fin 2) :
      aeval ![x,y] (pderiv i (rat l)) = aeval ![x,y] (pderiv i (poly l)) := by
    rw [rat, pderiv_map, aeval_eq_eval₂Hom, eval₂Hom_map_hom, aeval_eq_eval₂Hom,
      show (algebraMap ℚ ℚ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℚ from Subsingleton.elim _ _]
  rw [regIff]
  simp only [Bad,Z,Set.mem_ofPred_eq,d,ratEv]

lemma smoothRat (l : L) (hs : ∀ x y : AlgQ, aeval ![x,y] (poly l) = 0 →
    ∃ i : Fin 2, aeval ![x,y] (pderiv i (poly l)) ≠ 0) : Reg (rat l) := by
  rw [regRat]
  intro u hu
  let i := algebraMap ℚ AlgQ
  have go (p : MvPolynomial (Fin 2) ℤ) (h : aeval ![u.1,u.2] p = 0) :
      aeval ![i u.1,i u.2] p = 0 := by
    rw [← map_zero i, ← h]
    clear h
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p j hp =>
      simp only [map_mul, aeval_X, hp]
      congr 1
      fin_cases j <;> rfl
  obtain ⟨j,hj⟩ := hs _ _ (go _ hu.1)
  exact hj (go _ (hu.2 j))

end

-- The two equations and the interpolation data constitute the certificate.
section
open Polynomial
def coord (a : ℚ) (v : Pt) := v.1 - a*v.2

def divisor (a : ℚ) (s : Finset Pt) : ℚ[X] := ∏ v ∈ s, (X-C (coord a v))

structure Chart (l : L) (B : List Pt) (q : L) where
  a : ℚ
  m : ℚ
  n : ℚ
  p : ℚ[X]
  u : ℚ[X]
  j : ℚ[X]
  k : ℚ[X]
  h : ℚ[X]
  hm : m ≠ 0
  hn : n ≠ 0
  free : ∀ x, h.eval x ≠ 0
  interp : ∀ v ∈ B, p.eval (coord a v) = v.2
  src : MvPolynomial.C m * shear a (rat l) = inputForm j k (divisor a B.toFinset) h p
  tgt : rat q = MvPolynomial.C n * outputForm j k (divisor a B.toFinset) h u
  deg : (HilbertSingularDecisionAux.poly q).totalDegree = 3 + B.length

lemma divNZ (a : ℚ) (s : Finset Pt) : divisor a s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

lemma divEval (a x : ℚ) (s : Finset Pt) :
    (divisor a s).eval x = 0 ↔ ∃ v ∈ s, x = coord a v := by
  simp [divisor, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma divCoprime (a : ℚ) (s : Finset Pt) (h : ℚ[X])
    (hh : ∀ v ∈ s, h.eval (coord a v) ≠ 0) : IsCoprime (divisor a s) h := by
  apply IsCoprime.prod_left
  intro v hv
  rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot]
  exact hh v hv

abbrev extQ := mapRingHom (algebraMap ℚ AlgQ)
lemma extInject : Function.Injective extQ := Polynomial.map_injective _ (algebraMap ℚ AlgQ).injective

lemma changeBase (p : ℚ[X][X]) :
    liftQ (bv p) = Bivariate.equivMvPolynomial AlgQ (p.map extQ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, map_add,hp,hq]
  | monomial i a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, Polynomial.map_add, map_add,ha,hb]
    | monomial j r =>
      simp [← C_mul_X_pow_eq_monomial, bv, liftQ, extQ]

lemma changeTaylor (p : ℚ[X][X]) (u : ℚ[X]) :
    (taylorEquiv u p).map extQ = taylorEquiv (extQ u) (p.map extQ) := by
  change (taylor u p).map _ = taylor _ _
  simp [taylor_apply, map_comp]

lemma absShear {l : L} (ha : Abs l) (a m : ℚ) (hm : m ≠ 0) :
    Irreducible (liftQ (MvPolynomial.C m * shear a (rat l))) := by
  have hs (p : QP) : liftQ (shear a p) = tilt (algebraMap ℚ AlgQ a) (liftQ p) := by
    change _ = shear _ _
    induction p using MvPolynomial.induction_on with
    | C r => simp [liftQ,shear]
    | add p q h g => rw [map_add,map_add,map_add,map_add,h,g]
    | mul_X p i h =>
      rw [map_mul,map_mul,map_mul,map_mul,h]
      fin_cases i <;> simp [liftQ,shear]
  rw [map_mul,hs,irreducible_isUnit_mul (((isUnit_iff_ne_zero.mpr hm).map
    (MvPolynomial.C : ℚ →+* QP)).map liftQ)]
  exact ((absRat l).mp ha).map _

lemma absIn {j k d h p : ℚ[X]} (ha : Irreducible (liftQ (inputForm j k d h p))) :
    Irreducible (cub 1 (extQ j) (extQ k) (extQ d * extQ h)) := by
  rwa [← toInput, changeBase, MulEquiv.irreducible_iff, changeTaylor, MulEquiv.irreducible_iff,
    cubMap,map_one,map_mul] at ha

lemma absOut {l q : L} {B : List Pt} (w : Chart l B q) (ha : Abs l) : Abs q := by
  have hs := absShear ha w.a w.m w.hm
  rw [w.src] at hs
  have hh : w.h ≠ 0 := fun he => w.free 0 (by rw [he,eval_zero])
  have hd := divNZ w.a B.toFinset
  have ir := recipIrred (absIn hs) ((map_ne_zero_iff extQ extInject).mpr hd)
    ((map_ne_zero_iff extQ extInject).mpr hh)
    ((divCoprime _ _ _ (fun v _ => w.free (coord w.a v))).map extQ)
  rw [absRat, w.tgt, map_mul, irreducible_isUnit_mul (((isUnit_iff_ne_zero.mpr w.hn).map
    (MvPolynomial.C : ℚ →+* QP)).map liftQ), ← toOutput, changeBase, MulEquiv.irreducible_iff,
    changeTaylor, MulEquiv.irreducible_iff,cubMap,map_neg,map_mul,map_neg,map_pow]
  exact ir

end

-- The inverse relation z w = -H never requires dividing by D.
section
open Polynomial TrivSqZeroExt
variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma atShear (f : QP) (a : ℚ) (x y : R) :
    MvPolynomial.aeval ![x,y] (shear a f) =
    MvPolynomial.aeval ![x + algebraMap ℚ R a * y,y] f := by
  rw [shear, MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

lemma atInc (x y : R) (p : ℚ[X]) : MvPolynomial.aeval ![x,y] (inc p) = aeval x p := by
  induction p using Polynomial.induction_on' with
  | add p q h g => rw [map_add,map_add,map_add,h,g]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial, inc, bv]

lemma fstEval (x : Dual) (p : ℚ[X]) : (aeval x p).fst = p.eval x.fst := by
  induction p using Polynomial.induction_on' with
  | add p q h g => rw [map_add, fst_add, eval_add, h,g]
  | monomial n a => simp [aeval_monomial,eval_monomial,algebraMap_eq_inl]

def leftEq (j k d h : R) (z : R) := z^3 + j*z^2 + k*z + d*h
def rightEq (j k d h : R) (w : R) := d*w^3 + (-k)*w^2 + (j*h)*w + -(h^2)
lemma relEq {S : Type} [CommRing S] (j k d h z w : S) (hzw : z*w = -h)
    (hw : IsUnit w) (hh : IsUnit h) :
    leftEq j k d h z = 0 ↔ rightEq j k d h w = 0 := by
  have eq : w^3 * leftEq j k d h z = h * rightEq j k d h w := by
    rw [show h = -(z*w) by rw [hzw,neg_neg]]
    unfold leftEq rightEq
    ring
  rw [← (hw.pow 3).mul_right_inj, mul_zero, eq, ← mul_zero h, hh.mul_right_inj, mul_zero]

variable {l q : L} {B : List Pt}

lemma atInput (w : Chart l B q) (x y : R) :
    algebraMap ℚ R w.m * MvPolynomial.aeval ![x+algebraMap ℚ R w.a*y,y] (rat l) =
    leftEq (aeval x w.j) (aeval x w.k) (aeval x (divisor w.a B.toFinset))
      (aeval x w.h) (y-aeval x w.p) := by
  have e := congrArg (MvPolynomial.aeval ![x,y]) w.src
  simpa only [inputForm, leftEq, map_mul, map_pow, map_add, map_sub, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, atShear, atInc, Matrix.cons_val_one, Matrix.cons_val_zero] using e

lemma atOutput (w : Chart l B q) (x t : R) :
    MvPolynomial.aeval ![x,t] (rat q) =
    algebraMap ℚ R w.n * rightEq (aeval x w.j) (aeval x w.k)
      (aeval x (divisor w.a B.toFinset)) (aeval x w.h) (t+aeval x w.u) := by
  rw [w.tgt]
  simp only [outputForm, rightEq, map_mul, map_pow, map_add, map_neg, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, atInc, Matrix.cons_val_one, Matrix.cons_val_zero]

lemma atOld (w : Chart l B q) (x y : ℚ) :
    (x+w.a*y,y) ∈ Z l ↔ leftEq (w.j.eval x) (w.k.eval x)
      ((divisor w.a B.toFinset).eval x) (w.h.eval x) (y-w.p.eval x) = 0 := by
  have e := atInput w x y
  rw [ratEv] at e
  change _ ↔ leftEq _ _ _ _ _ = 0
  exact (show MvPolynomial.aeval ![x+w.a*y,y] (HilbertSingularDecisionAux.poly l) = 0 ↔
    _ from (mul_eq_zero.trans (or_iff_right w.hm)).symm.trans (iff_of_eq (congrArg (· = 0) e)))

lemma atNew (w : Chart l B q) (x t : ℚ) :
    (x,t) ∈ Z q ↔ rightEq (w.j.eval x) (w.k.eval x)
      ((divisor w.a B.toFinset).eval x) (w.h.eval x) (t+w.u.eval x) = 0 := by
  have e := atOutput w x t
  rw [ratEv] at e
  exact (iff_of_eq (congrArg (· = 0) e)).trans (mul_eq_zero.trans (or_iff_right w.hn))

lemma wNZ (w : Chart l B q) (x t : ℚ) (ht : (x,t) ∈ Z q) :
    t + w.u.eval x ≠ 0 := by
  intro he
  have hz := (atNew w x t).mp ht
  simp [rightEq,he,w.free x] at hz

lemma deleted (w : Chart l B q) (x y : ℚ) (hy : (x+w.a*y,y) ∈ Z l) :
    (x+w.a*y,y) ∈ B ↔ y - w.p.eval x = 0 := by
  constructor
  · intro h
    have e := w.interp _ h
    simp [coord] at e
    exact sub_eq_zero.mpr e.symm
  intro h
  have e := (atOld w x y).mp hy
  simp [leftEq,h,w.free x] at e
  obtain ⟨v,hv,rfl⟩ := (divEval _ _ _).mp e
  have hv' := List.mem_toFinset.mp hv
  rw [w.interp _ hv'] at h
  rw [sub_eq_zero.mp h,coord,sub_add_cancel,Prod.mk.eta]
  exact hv'

def recip (h z : ℚ) := -h/z
lemma recipEq {h z : ℚ} (hz : z ≠ 0) : z*recip h z = -h := by
  rw [recip,mul_div_cancel₀ _ hz]
lemma recipNZ {h z : ℚ} (hh : h ≠ 0) (hz : z ≠ 0) : recip h z ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr hh) hz
lemma recipTwice {h z : ℚ} (hh : h ≠ 0) (hz : z ≠ 0) : recip h (recip h z) = z := by
  exact mul_left_cancel₀ (recipNZ hh hz) ((recipEq (recipNZ hh hz)).trans
    ((mul_comm _ _).trans (recipEq hz)).symm)

def oldY (w : Chart l B q) (x t : ℚ) :=
  recip (w.h.eval x) (t+w.u.eval x) + w.p.eval x

def fromNew (w : Chart l B q) (v : Z q) : {v : Pt | v ∈ Z l ∧ v ∉ B} := by
  rcases v with ⟨⟨x,t⟩,ht⟩
  have hw := wNZ w x t ht
  have hy : (x+w.a*oldY w x t,oldY w x t) ∈ Z l := by
    rw [atOld,oldY,add_sub_cancel_right]
    exact (relEq _ _ _ _ _ _ ((mul_comm _ _).trans (recipEq hw)) (isUnit_iff_ne_zero.mpr hw)
      (isUnit_iff_ne_zero.mpr (w.free x))).mpr ((atNew w x t).mp ht)
  refine ⟨_,hy,?_⟩
  rw [deleted w _ _ hy,oldY,add_sub_cancel_right]
  exact recipNZ (w.free x) hw

def toNew (w : Chart l B q) (v : {v : Pt | v ∈ Z l ∧ v ∉ B}) : Z q := by
  let x := coord w.a v.val
  let y := v.val.2
  have he : (x+w.a*y,y) = v.val := Prod.ext (sub_add_cancel _ _) rfl
  have hy : (x+w.a*y,y) ∈ Z l := he.symm ▸ v.property.1
  have hz : y-w.p.eval x ≠ 0 := by
    rw [Ne, ← deleted w x y hy,he]
    exact v.property.2
  refine ⟨(x,recip (w.h.eval x) (y-w.p.eval x)-w.u.eval x), ?_⟩
  rw [atNew,sub_add_cancel]
  exact (relEq _ _ _ _ _ _ (recipEq hz) (isUnit_iff_ne_zero.mpr (recipNZ (w.free x) hz))
    (isUnit_iff_ne_zero.mpr (w.free x))).mp ((atOld w x y).mp hy)

lemma points (w : Chart l B q) :
    Nonempty (Z q ≃ {v : Pt | v ∈ Z l ∧ v ∉ B}) := by
  refine ⟨⟨fromNew w,toNew w,?_,?_⟩⟩
  · rintro ⟨⟨x,t⟩,ht⟩
    apply Subtype.ext
    have hw := wNZ w x t ht
    simp only [toNew,fromNew,coord,add_sub_cancel_right,oldY,recipTwice (w.free x) hw]
  rintro ⟨⟨a,y⟩,hy,hb⟩
  let x := a-w.a*y
  have he : x+w.a*y = a := sub_add_cancel _ _
  have hy' : (x+w.a*y,y) ∈ Z l := by rwa [he]
  have hz : y-w.p.eval x ≠ 0 := by rwa [Ne, ← deleted w _ _ hy',he]
  apply Subtype.ext
  let t := recip (w.h.eval x) (y-w.p.eval x) - w.u.eval x
  change (x+w.a*oldY w x t,oldY w x t) = (a,y)
  unfold t
  simp only [oldY,sub_add_cancel,recipTwice (w.free x) hz, he]

end

section
open Polynomial TrivSqZeroExt
variable {l q : L} {B : List Pt}

lemma regular (w : Chart l B q) (hl : Reg (rat l)) : Reg (rat q) := by
  intro x t hbad
  have ht : (x,t) ∈ Z q := by
    have hz := (jetZero _ _ _ hbad).1
    rw [ratEv] at hz
    exact hz
  have hw := wNZ w x t ht
  let y := oldY w x t
  have hy : y - w.p.eval x = recip (w.h.eval x) (t+w.u.eval x) := add_sub_cancel_right _ _
  have hn := recipNZ (w.free x) hw
  apply hl (x+w.a*y) y
  intro A Y hA hY
  let a := algebraMap ℚ Dual w.a
  let X := A-a*Y
  have hx : X.fst = x := by
    simp [X,a,algebraMap_eq_inl,hA,hY]
  let Z₁ := Y-aeval X w.p
  have hz : Z₁.fst = recip (w.h.eval x) (t+w.u.eval x) := by
    unfold Z₁
    rw [fst_sub, hY, fstEval, hx, hy]
  let H := aeval X w.h
  have he : H.fst = w.h.eval x := (fstEval _ _).trans (by rw [hx])
  let W := -H * Z₁⁻¹
  have ew : W.fst = t+w.u.eval x := by
    unfold W
    rw [fst_mul,fst_neg,he,fst_inv,hz,← div_eq_mul_inv]
    exact recipTwice (w.free x) hw
  let T := W - aeval X w.u
  have et : T.fst = t := by
    unfold T
    rw [fst_sub,ew,fstEval,hx,add_sub_cancel_right]
  have hout := hbad X T hx et
  rw [atOutput, show T + aeval X w.u = W from sub_add_cancel _ _] at hout
  have hu : IsUnit (algebraMap ℚ Dual w.n) := (isUnit_iff_ne_zero.mpr w.hn).map _
  have hr := hu.mul_right_injective (hout.trans (mul_zero _).symm)
  have eq : Z₁ * W = -H := by
    unfold W
    rw [mul_left_comm,TrivSqZeroExt.mul_inv_cancel (hz.symm ▸ hn : Z₁.fst ≠ 0),mul_one]
  have uw : IsUnit W := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (ew.symm ▸ hw))
  have uh : IsUnit H := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (he.symm ▸ w.free x))
  have heq := (relEq _ _ _ _ _ _ eq uw uh).mpr hr
  have hin := (atInput w X Y).trans heq
  rw [show X + algebraMap ℚ Dual w.a * Y = A from sub_add_cancel _ _] at hin
  have um : IsUnit (algebraMap ℚ Dual w.m) := (isUnit_iff_ne_zero.mpr w.hm).map _
  exact um.mul_right_injective (hin.trans (mul_zero _).symm)

end

-- Choose a direction transverse at every marked point and separating their projections.
section
open Polynomial Filter HilbertSingularDecisionAux

def Transverse (f : QP) (v : Pt) (a : ℚ) :=
  MvPolynomial.aeval (S₁ := Dual) ![(v.1,a),(v.2,1)] f ≠ 0

lemma directions (p : QP) (s : Finset Pt) (hr : Reg p) (hd : p.totalDegree = 3) :
    ∃ a : ℚ, ((traceLine p).coeff 3).eval a ≠ 0 ∧ Set.InjOn (coord a) s ∧
      ∀ v ∈ s, Transverse p v a := by
  have h1 : ∀ᶠ a : ℚ in cofinite, ((traceLine p).coeff 3).eval a ≠ 0 := by
    filter_upwards [((traceLine p).coeff 3).roots.toFinset.eventually_cofinite_notMem] with a ha
    exact fun e => ha (Multiset.mem_toFinset.mpr ((mem_roots (traceNe p hd)).mpr e))
  have h2 : ∀ᶠ a : ℚ in cofinite, ∀ v ∈ s, ∀ u ∈ s, coord a v = coord a u → v = u := by
    apply (eventually_all_finset s).mpr
    intro v _
    apply (eventually_all_finset s).mpr
    intro u _
    filter_upwards [eventually_cofinite_ne ((v.1-u.1)/(v.2-u.2))] with a ha
    unfold coord
    intro h
    by_cases e : v.2 = u.2
    · rw [e] at h
      exact Prod.ext (by linarith) e
    exact (ha ((eq_div_iff (sub_ne_zero.mpr e)).mpr (by linear_combination -h))).elim
  have h3 : ∀ᶠ a : ℚ in cofinite, ∀ v ∈ s, Transverse p v a := by
    apply (eventually_all_finset s).mpr
    intro v _
    let d := fun i : Fin 2 => MvPolynomial.aeval ![v.1,v.2] (MvPolynomial.pderiv i p)
    filter_upwards [eventually_cofinite_ne (-d 1/d 0)] with a ha
    intro e
    have h := jet p ((v.1,a) : Dual) ((v.2,1) : Dual)
    have he : MvPolynomial.aeval ![v.1,v.2] p = 0 := h.1.symm.trans (congrArg TrivSqZeroExt.fst e)
    have hg : 0 = d 0 * a + d 1 * 1 := (congrArg TrivSqZeroExt.snd e).symm.trans h.2
    by_cases hz : d 0 = 0
    · apply (regIff p).mp hr v
      refine ⟨he, ?_⟩
      rw [Fin.forall_fin_two]
      exact ⟨hz,show d 1 = 0 by simpa [hz] using hg.symm⟩
    exact ha ((eq_div_iff hz).mpr (by linear_combination -hg))
  obtain ⟨a,ha,hb,hc⟩ := (h1.and (h2.and h3)).exists
  exact ⟨a,ha,fun v hv u hu => hb v hv u hu,hc⟩

lemma normalizeForm (p : QP) (a : ℚ) (hd : p.totalDegree = 3)
    (hn : ((traceLine p).coeff 3).eval a ≠ 0) :
    ∃ (m : ℚ) (A B C₀ : ℚ[X]), m ≠ 0 ∧ A.natDegree ≤ 1 ∧ B.natDegree ≤ 2 ∧
      C₀.natDegree ≤ 3 ∧ MvPolynomial.C m * shear a p = bv (cub 1 A B C₀) := by
  let f := bv.symm (shear a p)
  have df : (bv f).totalDegree ≤ 3 := by
    rw [show bv f = shear a p from bv.apply_symm_apply _]
    exact (shearDeg a p).trans hd.le
  obtain ⟨ef,ha,hb,hc⟩ := asCub f df
  let r := (f.coeff 3).coeff 0
  have hr : r ≠ 0 := by
    rw [← leadingShear] at hn
    unfold r
    rw [coeff_zero_eq_eval_zero]
    exact hn
  let m := r⁻¹
  have scale (x : ℚ[X]) : (C m*x).natDegree ≤ x.natDegree := natDegree_C_mul_le _ _
  refine ⟨m,_,_,_,inv_ne_zero hr,(scale _).trans ha,(scale _).trans hb,(scale _).trans hc,?_⟩
  apply bv.symm.injective
  rw [map_mul, AlgEquiv.symm_apply_apply, show bv.symm (MvPolynomial.C m) = C (C m) by simp [bv]]
  change C (C m)*f = _
  conv => lhs; rw [ef]
  have e : C (C m)*C (C r) = (1 : ℚ[X][X]) := by rw [← map_mul,← map_mul, inv_mul_cancel₀ hr,map_one,map_one]
  change C (C m) * cub (C r) _ _ _ = _
  simp only [cub,map_mul,map_one,mul_add,← mul_assoc,e]

lemma translateForm (a b c p d h : ℚ[X]) (he : p^3+a*p^2+b*p+c = d*h) :
    bv (cub 1 a b c) = inputForm (3*p+a) (3*p^2+2*a*p+b) d h p := by
  rw [← toInput, ← he]
  have e := cubShift (1 : ℚ[X]) a b c p
  simp only [mul_one,one_mul] at e
  rw [← e]
  change _ = bv (taylor (-p) (taylor p _))
  rw [taylor_taylor, neg_add_cancel,taylor_zero]

lemma ratDeg (l : L) : (rat l).totalDegree = (poly l).totalDegree := by
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  simp only [rat, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ inj]

end

-- Interpolate the removed points and use a single Hilbert specialization.
section
open Polynomial HilbertSingularDecisionAux

lemma evalBv (A B D : ℚ[X]) (x y : ℚ) :
    MvPolynomial.aeval ![x,y] (bv (cub 1 A B D)) =
      y^3+A.eval x*y^2+B.eval x*y+D.eval x := by
  rw [show bv (cub 1 A B D) = MvPolynomial.X 1 ^ 3 +
    inc A * MvPolynomial.X 1 ^ 2 + inc B * MvPolynomial.X 1 + inc D by
      simp [bv,cub,inc]]
  simp only [map_add,map_mul,map_pow,MvPolynomial.aeval_X,Matrix.cons_val_one,
    Matrix.cons_val_zero,atInc]
  rfl

lemma tangentTest (p : QP) (v : Pt) (m a : ℚ) (hm : m ≠ 0) (ht : Transverse p v a)
    (j k d h r : ℚ[X]) (he : MvPolynomial.C m * shear a p = inputForm j k d h r)
    (hv : r.eval (coord a v) = v.2) (hd : d.eval (coord a v) = 0) :
    k.eval (coord a v) ≠ 0 := by
  intro hk
  let i := algebraMap ℚ Dual
  let x := i (coord a v)
  let y := i v.2 + DualNumber.eps
  have ha : x + i a*y = ((v.1,a) : Dual) := by
    apply TrivSqZeroExt.ext <;> simp [x,y,i,TrivSqZeroExt.algebraMap_eq_inl,coord]
  have hy : y = ((v.2,1) : Dual) := by
    apply TrivSqZeroExt.ext <;> simp [y,i,TrivSqZeroExt.algebraMap_eq_inl]
  have hx (f : ℚ[X]) : aeval x f = i (f.eval (coord a v)) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  have hzero : MvPolynomial.aeval ![x,y] (inputForm j k d h r) = 0 := by
    have eq : y - aeval x r = DualNumber.eps := by rw [hx,hv]; exact add_sub_cancel_left _ _
    simp only [inputForm,map_add,map_mul,map_pow,map_sub,MvPolynomial.aeval_X,
      Matrix.cons_val_one,Matrix.cons_val_zero,atInc,eq]
    simp only [hx,hk,hd,map_zero]
    rw [pow_succ, DualNumber.eps_pow_two]
    ring
  rw [← he, map_mul, MvPolynomial.aeval_C,atShear,ha,hy] at hzero
  exact ht (((isUnit_iff_ne_zero.mpr hm).map i).mul_right_injective (hzero.trans (mul_zero _).symm))

lemma perturb {l : L} (ha : Abs l) {a m : ℚ} (hm : m ≠ 0)
    (A B C₀ r d h : ℚ[X]) (hd : 0 < d.natDegree)
    (he : r^3+A*r^2+B*r+C₀ = d*h)
    (ef : MvPolynomial.C m * shear a (rat l) = bv (cub 1 A B C₀))
    (hk : IsCoprime d (3*r^2+2*A*r+B))
    (hr : r.natDegree ≤ d.natDegree) :
    ∃ p H : ℚ[X], p.natDegree ≤ d.natDegree ∧
      (∀ x : ℚ, d.eval x = 0 → p.eval x = r.eval x) ∧
      p^3+A*p^2+B*p+C₀ = d*H ∧ ∀ x : ℚ, H.eval x ≠ 0 := by
  let j := 3*r+A
  let k := 3*r^2+2*A*r+B
  have hi := absShear ha a m hm
  rw [ef,translateForm _ _ _ _ _ _ he] at hi
  have hir : Irreducible (cub 1 j k (d*h)) := by
    apply (cubM j k (d*h)).isPrimitive.irreducible_of_irreducible_map_of_injective extInject
    rw [cubMap,map_one,map_mul]
    exact absIn hi
  obtain ⟨t,ht⟩ := chooseParam hir hd hk
  refine ⟨r+C t*d,(cub (d^2) (j*d) k h).eval (C t),
    natDegree_add_le _ _ |>.trans (max_le hr (natDegree_C_mul_le _ _)),?_,?_,ht⟩
  · intro x hx
    simp [hx]
  · rw [cubEval]
    unfold j k
    linear_combination he

lemma integralOut (f : QP) (hf : 0 < f.totalDegree) :
    ∃ q : L, ∃ n : ℚ, n ≠ 0 ∧ rat q = MvPolynomial.C n*f ∧
      (poly q).totalDegree = f.totalDegree := by
  obtain ⟨N,g,hN,hg⟩ := clear_denom_mv f
  have hn : (N : ℚ) ≠ 0 := by positivity
  have eq : rat (toBivList g) = MvPolynomial.C (N:ℚ)*f := by
    rwa [rat,poly_toBivList]
  refine ⟨toBivList g,N,hn,eq,?_⟩
  have h0 : f ≠ 0 := fun h => by simp [h] at hf
  rw [← ratDeg,eq,MvPolynomial.totalDegree_mul_of_isDomain
    (MvPolynomial.C_ne_zero.mpr hn) h0,MvPolynomial.totalDegree_C,zero_add]

lemma existsChart (l : L) (B : List Pt) (ha : Abs l) (hr : Reg (rat l))
    (hd : (poly l).totalDegree = 3) (hb : ∀ v ∈ B, v ∈ Z l) (hn : B.Nodup)
    (hne : B ≠ []) : ∃ q, Nonempty (Chart l B q) := by
  let s := B.toFinset
  have hd' := (ratDeg l).trans hd
  obtain ⟨a,ht,hi,htr⟩ := directions (rat l) s hr hd'
  obtain ⟨m,A,E,G,hm,hA,hE,hG,ef⟩ := normalizeForm _ _ hd' ht
  let d := divisor a s
  let r := Lagrange.interpolate s (coord a) Prod.snd
  have he (v : Pt) (hv : v ∈ s) : r.eval (coord a v) = v.2 :=
    Lagrange.eval_interpolate_at_node _ hi hv
  have dd : d.natDegree = s.card := Lagrange.natDegree_nodal
  have dn : d.natDegree = B.length := dd.trans (List.toFinset_card_of_nodup hn)
  have dp : 0 < d.natDegree := dn.symm ▸ List.length_pos_iff.mpr hne
  have rd : r.natDegree ≤ d.natDegree := by
    rw [dd]
    exact natDegree_le_of_degree_le (Lagrange.degree_interpolate_lt Prod.snd hi).le
  have dv : d ∣ r^3+A*r^2+E*r+G := by
    apply Finset.prod_dvd_of_coprime
    · intro v hv u hu h
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr fun e => h (hi hv hu e)))
    intro v hv
    rw [dvd_iff_isRoot,IsRoot,eval_add,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_pow,
      he v hv,← evalBv,← ef,map_mul,atShear,ratEv]
    have hx : coord a v + algebraMap ℚ ℚ a*v.2 = v.1 := sub_add_cancel _ _
    rw [hx,show MvPolynomial.aeval ![v.1,v.2] (poly l) = 0 from hb v (List.mem_toFinset.mp hv),
      mul_zero]
  obtain ⟨h,eh⟩ := dv
  have hk : IsCoprime d (3*r^2+2*A*r+E) := by
    apply divCoprime
    intro v hv
    exact tangentTest _ v m a hm (htr v hv) _ _ d h r
      (ef.trans (translateForm _ _ _ _ _ _ eh)) (he v hv)
      ((divEval _ _ _).mpr ⟨v,hv,rfl⟩)
  obtain ⟨p,H,hp,ep,eH,hH⟩ := perturb ha hm A E G r d h dp eh ef hk rd
  let t := p^2+A*p+E
  let u := t/d
  let S := HMod.hMod t d
  have hS : S.natDegree ≤ d.natDegree := by
    by_cases e : S = 0
    · simp [e]
    exact (natDegree_lt_natDegree e (degree_mod_lt t (divNZ a s))).le
  have ho := outDegree A E G p d H u S dp hA hE hG hp hS eH
    (EuclideanDomain.div_add_mod t d).symm
  obtain ⟨q,n,nn,eq,dq⟩ := integralOut (outputForm (3*p+A) (3*p^2+2*A*p+E) d H u) (by rw [ho]; omega)
  refine ⟨q,⟨⟨a,m,n,p,u,3*p+A,3*p^2+2*A*p+E,H,hm,nn,hH,?_,
    ef.trans (translateForm _ _ _ _ _ _ eH),eq,dq.trans (ho.trans (by rw [dn]))⟩⟩⟩
  intro v hv
  have hv' := List.mem_toFinset.mpr hv
  exact (ep _ ((divEval _ _ _).mpr ⟨v,hv',rfl⟩)).trans (he _ hv')

end

-- Store a rational polynomial by its integral numerator and a nonzero denominator.
section
open MvPolynomial Primrec HilbertSingularDecisionAux
abbrev Raw := L × ℤ
def Stores (b : Raw) (p : QP) := b.2 ≠ 0 ∧ rat b.1 = C (b.2:ℚ) * p
def num (z : ℤ) : L := [(z,0,0)]
def plus (b c : Raw) : Raw :=
  (mulList (num c.2) b.1 ++ mulList (num b.2) c.1, b.2*c.2)
def times (b c : Raw) : Raw := (mulList b.1 c.1,b.2*c.2)
lemma plusP : Primrec₂ plus := by
  have p : Primrec num := list_cons.comp (pair Primrec.id (const (0,0))) (const [])
  exact (pair (list_append.comp
    (primrec_mulList.comp (p.comp (snd.comp snd)) (fst.comp fst))
    (primrec_mulList.comp (p.comp (snd.comp fst)) (fst.comp snd)))
    (primrec_int_mul.comp (snd.comp fst) (snd.comp snd))).to₂
lemma timesP : Primrec₂ times :=
  (pair (primrec_mulList.comp (fst.comp fst) (fst.comp snd))
    (primrec_int_mul.comp (snd.comp fst) (snd.comp snd))).to₂

lemma ratNum (z : ℤ) : rat (num z) = C (z:ℚ) := by simp [num,rat,poly]
lemma ratMul (a b : L) : rat (mulList a b) = rat a * rat b := by
  rw [rat,poly_mulList,map_mul]
lemma ratAdd (a b : L) : rat (a++b) = rat a + rat b := by rw [rat,poly_append,map_add]

lemma Stores.add {a b : Raw} {p q : QP} (ha : Stores a p) (hb : Stores b q) :
    Stores (plus a b) (p+q) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [plus,ratAdd,ratMul,ratNum,ha.2,hb.2,Int.cast_mul,map_mul]
  ring
lemma Stores.mul {a b : Raw} {p q : QP} (ha : Stores a p) (hb : Stores b q) :
    Stores (times a b) (p*q) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [times,ratMul,ha.2,hb.2,Int.cast_mul,map_mul]
  ring
lemma Stores.simple (l : L) : Stores (l,1) (rat l) := ⟨one_ne_zero, by simp⟩
lemma Stores.one : Stores (num 1,1) 1 := ⟨one_ne_zero, by simp [ratNum]⟩
lemma Stores.zero : Stores ([],1) 0 := ⟨one_ne_zero, by simp [rat,poly]⟩
lemma Stores.eq {a b : Raw} {p q : QP} (ha : Stores a p) (hb : Stores b q) :
    poly (mulList (num b.2) a.1) = poly (mulList (num a.2) b.1) ↔ p = q := by
  have inj := MvPolynomial.map_injective (σ := Fin 2) (Int.castRingHom ℚ)
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
  rw [← inj.eq_iff]
  change rat _ = rat _ ↔ _
  rw [ratMul,ratMul,ratNum,ratNum,ha.2,hb.2,mul_left_comm]
  have hn (z : ℤ) (hz : z ≠ 0) : (C (z:ℚ) : QP) ≠ 0 :=
    C_ne_zero.mpr (Int.cast_ne_zero.mpr hz)
  rw [mul_right_inj' (hn _ ha.1),mul_right_inj' (hn _ hb.1)]

variable {A B : Type} [Primcodable A] [Primcodable B]
def Rep (f : A → QP) := ∃ g : A → Raw, Primrec g ∧ ∀ a, Stores (g a) (f a)
variable {f g : A → QP}
lemma Rep.comp (hf : Rep f) {j : B → A} (hj : Primrec j) : Rep fun b => f (j b) := by
  obtain ⟨r,h,s⟩ := hf
  exact ⟨_,h.comp hj,fun b => s _⟩
lemma Rep.ratL {j : A → L} (hj : Primrec j) : Rep fun a => rat (j a) :=
  ⟨_,pair hj (const 1),fun _ => Stores.simple _⟩
lemma Rep.integer {j : A → ℤ} (hj : Primrec j) : Rep fun a => C (j a:ℚ) := by
  have hn : Primrec num := list_cons.comp (pair Primrec.id (const (0,0))) (const [])
  simpa only [ratNum] using Rep.ratL (hn.comp hj)
lemma Rep.fixed (p : QP) : Rep (fun _ : A => p) := by
  obtain ⟨n,q,hn,hq⟩ := clear_denom_mv p
  exact ⟨_,const (toBivList q,(n:ℤ)),fun _ => ⟨by simp [hn.ne'], by
    simpa only [rat,poly_toBivList,Int.cast_natCast] using hq⟩⟩
lemma Rep.add (hf : Rep f) (hg : Rep g) : Rep fun a => f a + g a := by
  obtain ⟨r,h,s⟩ := hf
  obtain ⟨t,k,v⟩ := hg
  exact ⟨_,plusP.comp h k,fun a => (s a).add (v a)⟩
lemma Rep.mul (hf : Rep f) (hg : Rep g) : Rep fun a => f a * g a := by
  obtain ⟨r,h,s⟩ := hf
  obtain ⟨t,k,v⟩ := hg
  exact ⟨_,timesP.comp h k,fun a => (s a).mul (v a)⟩
lemma Rep.neg (hf : Rep f) : Rep fun a => -f a := by
  simpa only [neg_one_mul] using (Rep.fixed (-1)).mul hf
lemma Rep.sub (hf : Rep f) (hg : Rep g) : Rep fun a => f a - g a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma Rep.eq (hf : Rep f) (hg : Rep g) : PrimrecPred fun a => f a = g a := by
  obtain ⟨r,h,s⟩ := hf
  obtain ⟨t,k,v⟩ := hg
  have hn : Primrec num := list_cons.comp (pair Primrec.id (const (0,0))) (const [])
  have hp : PrimrecRel fun l r : L => poly l = poly r :=
    Conjectures.CenterManuscripts.SparsePlaneEquality
  exact (hp.comp (primrec_mulList.comp (hn.comp (snd.comp k)) (fst.comp h))
    (primrec_mulList.comp (hn.comp (snd.comp h)) (fst.comp k))).of_eq (fun a => (s a).eq (v a))

end

section
open MvPolynomial Primrec HilbertSingularDecisionAux
variable {A B : Type} [Primcodable A] [Primcodable B]

lemma Rep.pow {f : A → QP} {n : A → ℕ} (hf : Rep f) (hn : Primrec n) :
    Rep fun a => f a ^ n a := by
  obtain ⟨g,hg,sg⟩ := hf
  let r (a : A) (m : ℕ) := Nat.rec (motive := fun _ => Raw) (num 1,1)
    (fun _ t => times t (g a)) m
  have hp : Primrec fun a => r a (n a) :=
    Primrec.nat_rec' (h := fun a p => times p.2 (g a)) hn (const (num 1,1))
      (timesP.comp (snd.comp snd) (hg.comp fst)).to₂
  refine ⟨_,hp,fun a => ?_⟩
  dsimp only
  generalize n a = m
  induction m with
  | zero => rw [pow_zero]; exact Stores.one
  | succ m ih => rw [pow_succ]; exact ih.mul (sg a)

lemma Rep.sum {l : A → List B} {f : A → B → QP} (hl : Primrec l)
    (hf : Rep (fun t : A × B => f t.1 t.2)) :
    Rep fun a => ((l a).map (f a)).sum := by
  obtain ⟨g,hg,sg⟩ := hf
  have hp := list_foldr (h := fun a p => plus (g (a,p.1)) p.2) hl
    (const (([],1) : Raw)) (plusP.comp (hg.comp (pair fst (fst.comp snd))) (snd.comp snd)).to₂
  refine ⟨_,hp,fun a => ?_⟩
  dsimp only
  induction l a with
  | nil => exact Stores.zero
  | cons b bs ih => rw [List.map_cons,List.sum_cons]; exact (sg (a,b)).add ih

lemma Rep.prod {l : A → List B} {f : A → B → QP} (hl : Primrec l)
    (hf : Rep (fun t : A × B => f t.1 t.2)) :
    Rep fun a => ((l a).map (f a)).prod := by
  obtain ⟨g,hg,sg⟩ := hf
  have hp := list_foldr (h := fun a p => times (g (a,p.1)) p.2) hl
    (const ((num 1,1) : Raw)) (timesP.comp (hg.comp (pair fst (fst.comp snd))) (snd.comp snd)).to₂
  refine ⟨_,hp,fun a => ?_⟩
  dsimp only
  induction l a with
  | nil => exact Stores.one
  | cons b bs ih => rw [List.map_cons,List.prod_cons]; exact (sg (a,b)).mul ih

lemma Rep.shearL {l : A → L} {a : A → ℚ} (hl : Primrec l) (ha : Rep fun t => C (a t)) :
    Rep fun t => shear (a t) (rat (l t)) := by
  let F (t : A) (e : ℤ × ℕ × ℕ) : QP :=
    C (e.1:ℚ)*(X 0 + C (a t)*X 1)^e.2.1 * X 1^e.2.2
  have he (t : A) : shear (a t) (rat (l t)) = ((l t).map (F t)).sum := by
    simp [F,rat,poly,shear,map_list_sum,List.map_map,Function.comp_def]
  simp_rw [he]
  apply Rep.sum hl
  exact ((Rep.integer (fst.comp snd)).mul (((Rep.fixed (X 0)).add
    ((ha.comp fst).mul (Rep.fixed (X 1)))).pow (fst.comp (snd.comp snd)))).mul
      ((Rep.fixed (X 1)).pow (snd.comp (snd.comp snd)))

abbrev Fr := ℤ × ℕ
abbrev Uni := List Fr × ℕ
abbrev PairCode := Fr × Fr
def frac (z : Fr) : ℚ := (z.1:ℚ) / (z.2+1:ℕ)
def uniZ (w : List Fr) : Polynomial ℤ :=
  (w.map fun t => Polynomial.C t.1 * Polynomial.X ^ t.2).sum
def uni (w : Uni) : Polynomial ℚ := Polynomial.C ((w.2+1:ℕ) : ℚ)⁻¹ *
  (uniZ w.1).map (Int.castRingHom ℚ)

lemma Rep.fracC {z : A → Fr} (hz : Primrec z) : Rep fun t => C (frac (z t)) := by
  have hp : Primrec num := list_cons.comp (pair Primrec.id (const (0,0))) (const [])
  refine ⟨_,pair (hp.comp (fst.comp hz)) (primrec_int_ofNat.comp (succ.comp (snd.comp hz))),?_⟩
  intro t
  have hn : ((z t).2.succ:ℚ) ≠ 0 := by positivity
  refine ⟨Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _),?_⟩
  change rat (num (z t).1) = C (↑(Int.ofNat (z t).2.succ):ℚ) * _
  rw [ratNum, ← map_mul]
  simp only [frac,Int.ofNat_eq_natCast,Int.cast_natCast]
  rw [mul_div_cancel₀ _ hn]

lemma Rep.uniAt {w : A → Uni} {x : A → QP} (hw : Primrec w) (hx : Rep x) :
    Rep fun a => Polynomial.aeval (x a) (uni (w a)) := by
  let F (a : A) (t : Fr) := C (t.1:ℚ)*x a ^ t.2
  have he (a : A) : Polynomial.aeval (x a) (uni (w a)) =
      C (frac (1,(w a).2)) * (((w a).1.map (F a)).sum) := by
    have e (l : List Fr) : Polynomial.aeval (x a) ((uniZ l).map (Int.castRingHom ℚ)) =
        (l.map (F a)).sum := by
      induction l with
      | nil => simp [uniZ]
      | cons b l ih =>
        rw [show uniZ (b::l) = Polynomial.C b.1 * Polynomial.X^b.2 + uniZ l by
          simp [uniZ], Polynomial.map_add, map_add, ih]
        simp [F]
    rw [uni, map_mul, e, Polynomial.aeval_C]
    simp [frac,algebraMap_eq]
  simp_rw [he]
  apply (Rep.fracC (pair (const 1) (snd.comp hw))).mul
  apply Rep.sum (fst.comp hw)
  exact (Rep.integer (fst.comp snd)).mul ((hx.comp fst).pow (snd.comp snd))

lemma Rep.embed {w : A → Uni} (hw : Primrec w) : Rep fun a => inc (uni (w a)) := by
  have e (p : Polynomial ℚ) : Polynomial.aeval (X 0 : QP) p = inc p := by
    induction p using Polynomial.induction_on' with
    | add f g h k => rw [map_add,map_add,h,k]
    | monomial n r => simp [inc,bv,← Polynomial.C_mul_X_pow_eq_monomial, algebraMap_eq]
  simpa only [e] using Rep.uniAt hw (Rep.fixed (X 0))

end

-- Bound both entries of a reduced rational root before testing the finite list.
section
open Polynomial Primrec HilbertSingularDecisionAux

lemma encodeFrac (q : ℚ) : ∃ v, frac v = q := by
  refine ⟨(q.num,q.den-1),?_⟩
  unfold frac
  dsimp only
  rw [Nat.sub_add_cancel q.pos, Rat.num_div_den]

lemma encodeZ (p : ℤ[X]) : ∃ w, uniZ w = p := by
  refine ⟨p.support.toList.map (fun i => (p.coeff i,i)), ?_⟩
  simp only [uniZ, List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ p.support.nodup_toList, Finset.toList_toFinset]
  exact p.as_sum_support_C_mul_X_pow.symm

lemma encodeUni (p : ℚ[X]) : ∃ w, uni w = p := by
  obtain ⟨n,f,hn,hf⟩ := clear_denom_poly p
  obtain ⟨w,hw⟩ := encodeZ f
  refine ⟨(w,n-1),?_⟩
  have he : (n:ℚ) ≠ 0 := by positivity
  simp only [uni,hw,Nat.sub_add_cancel hn,hf,← mul_assoc,← map_mul,inv_mul_cancel₀ he,map_one,one_mul]

def bound (w : Uni) := (w.1.map (fun t => t.1.natAbs)).sum + 1

lemma bounded (l : List Fr) (i : ℕ) :
    ((uniZ l).coeff i).natAbs ≤ (l.map (fun t => t.1.natAbs)).sum := by
  induction l with
  | nil => simp [uniZ]
  | cons t l ih =>
    rw [show uniZ (t::l) = C t.1 * X^t.2 + uniZ l by simp [uniZ],
      coeff_add,coeff_C_mul_X_pow,List.map_cons,List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (by split <;> simp) ih)

def rawVal (t : Fr) := frac (t.1,t.2-1)
lemma rootTest (w : Uni) :
    (∀ t ∈ reducedPairs (bound w), (uni w).eval (rawVal t) ≠ 0) ↔
    ∀ x, (uni w).eval x ≠ 0 := by
  refine ⟨?_,fun h t _ => h _⟩
  intro h x hx
  have hz : uniZ w.1 ≠ 0 := by
    intro he
    apply h (0,1) ((mem_reducedPairs _ _).mpr (by simp [bound]))
    simp [uni,he]
  have he : Polynomial.aeval x (uniZ w.1) = 0 := by
    have hp : ((w.2+1:ℕ) : ℚ) ≠ 0 := by positivity
    rw [uni,eval_mul,eval_C,mul_eq_zero,or_iff_right (inv_ne_zero hp),eval_map] at hx
    exact hx
  have hb : 1 ≤ bound w := Nat.succ_pos _
  obtain ⟨h1,h2⟩ := rat_root_bound_of_poly hz he hb
    (fun i => (bounded _ i).trans (Nat.le_succ _))
  apply h (x.num,x.den) ((mem_reducedPairs _ _).mpr ⟨h1,x.pos,h2,x.reduced⟩)
  simpa only [rawVal,frac,Nat.sub_add_cancel x.pos,Rat.num_div_den] using hx

variable {A B : Type} [Primcodable A] [Primcodable B]

lemma repRaw {t : A → Fr} (ht : Primrec t) : Rep fun a => MvPolynomial.C (rawVal (t a)) :=
  Rep.fracC (pair (fst.comp ht) (nat_sub.comp (snd.comp ht) (const 1)))

lemma repEval {w : A → Uni} {x : A → ℚ} (hw : Primrec w)
    (hx : Rep fun a => MvPolynomial.C (x a)) :
    Rep fun a => MvPolynomial.C ((uni (w a)).eval (x a)) := by
  have e (a : A) : aeval (MvPolynomial.C (x a) : QP) (uni (w a)) =
      MvPolynomial.C ((uni (w a)).eval (x a)) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  simpa only [e] using Rep.uniAt hw hx

lemma repEq {x y : A → ℚ} (hx : Rep fun a => MvPolynomial.C (x a))
    (hy : Rep fun a => MvPolynomial.C (y a)) : PrimrecPred fun a => x a = y a :=
  (hx.eq hy).of_eq fun _ => (MvPolynomial.C_injective (Fin 2) ℚ).eq_iff

lemma allP {l : A → List B} {p : A → B → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun t : A × B => p t.1 t.2) :
    PrimrecPred fun a => ∀ b ∈ l a, p a b := by
  have e : PrimrecRel fun b a => p a b := hp.comp (pair snd fst)
  exact e.forall_mem_list.comp hl Primrec.id

lemma freeP : PrimrecPred fun w : Uni => ∀ x, (uni w).eval x ≠ 0 := by
  have h : Primrec bound := succ.comp (list_sum (list_map fst
    (primrec_int_natAbs.comp (fst.comp snd)).to₂))
  have hz : Rep (fun _ : Uni × Fr => MvPolynomial.C (0:ℚ)) := Rep.fixed _
  exact (allP (p := fun w t => (uni w).eval (rawVal t) ≠ 0)
    (primrec_reducedPairs.comp h) (repEq (repEval fst (repRaw snd)) hz).not).of_eq rootTest

end

section
open MvPolynomial Primrec HilbertSingularDecisionAux

def readPt (b : PairCode) : Pt := (mkRatSafe b.1,mkRatSafe b.2)
def dList (a : ℚ) (b : List Pt) :=
  (b.map fun v => Polynomial.X - Polynomial.C (coord a v)).prod

lemma dEq (a : ℚ) {b : List Pt} (hb : b.Nodup) :
    dList a b = divisor a b.toFinset := (List.prod_toFinset _ hb).symm

lemma readP : Primrec readPt :=
  pair (primrec_mkRatSafe.comp fst) (primrec_mkRatSafe.comp snd)

variable {A : Type} [Primcodable A]

lemma repSafe {v : A → Fr} (hv : Primrec v) : Rep fun t => C (mkRatSafe (v t)) := by
  obtain ⟨g,hg,sg⟩ := repRaw hv
  let ok (t : A) := 0 < (v t).2 ∧ (v t).1.natAbs.Coprime (v t).2
  have hp : PrimrecPred ok :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp (fst.comp hv)) (snd.comp hv)
  classical
  refine ⟨_,Primrec.ite hp hg (const (([],1) : Raw)),?_⟩
  intro t
  dsimp only
  split
  next h =>
    have e : mkRatSafe (v t) = rawVal (v t) := by
      rw [mkRatSafe_eq_div h,rawVal,frac]
      dsimp only
      rw [Nat.sub_add_cancel h.1]
    rw [e]
    exact sg t
  next h =>
    rw [show mkRatSafe (v t) = 0 from dite_eq_right h,map_zero]
    exact Stores.zero

lemma repCoord {v : A → PairCode} {a : A → Fr} (hv : Primrec v) (ha : Primrec a) :
    Rep fun t => C (coord (frac (a t)) (readPt (v t))) := by
  simp only [coord,readPt,map_sub,map_mul]
  exact (repSafe (fst.comp hv)).sub ((Rep.fracC ha).mul (repSafe (snd.comp hv)))

lemma repDiv {l : A → List PairCode} {a : A → Fr} (hl : Primrec l) (ha : Primrec a) :
    Rep fun t => inc (dList (frac (a t)) ((l t).map readPt)) := by
  let F (t : A) (v : PairCode) : QP := X 0 - C (coord (frac (a t)) (readPt v))
  have e (t : A) : inc (dList (frac (a t)) ((l t).map readPt)) = ((l t).map (F t)).prod := by
    simp [F,inc,bv,dList,map_list_prod,List.map_map,Function.comp_def]
  simp_rw [e]
  exact Rep.prod (f := F) hl ((Rep.fixed _).sub (repCoord snd (ha.comp fst)))

abbrev W := (L × List PairCode) × (Fr × Fr × Fr) × (Uni × Uni) × Uni × Uni × Uni
abbrev Inp := L × List Pt
abbrev TestArg := Inp × W
abbrev out (s : W) := s.1.1
abbrev pts (s : W) := s.1.2
abbrev aa (s : W) := s.2.1.1
abbrev mm (s : W) := s.2.1.2.1
abbrev nn (s : W) := s.2.1.2.2
abbrev pp (s : W) := s.2.2.1.1
abbrev uu (s : W) := s.2.2.1.2
abbrev jj (s : W) := s.2.2.2.1
abbrev kk (s : W) := s.2.2.2.2.1
abbrev hh (s : W) := s.2.2.2.2.2
abbrev dd (s : W) := dList (frac (aa s)) ((pts s).map readPt)

def Pass (t : Inp) (s : W) : Prop :=
  (pts s).map readPt = t.2 ∧
  frac (mm s) ≠ 0 ∧ frac (nn s) ≠ 0 ∧
  (∀ x, (uni (hh s)).eval x ≠ 0) ∧
  (∀ v ∈ pts s, (uni (pp s)).eval (coord (frac (aa s)) (readPt v)) = (readPt v).2) ∧
  C (frac (mm s)) * shear (frac (aa s)) (rat t.1) =
    inputForm (uni (jj s)) (uni (kk s)) (dd s) (uni (hh s)) (uni (pp s)) ∧
  rat (out s) = C (frac (nn s)) *
    outputForm (uni (jj s)) (uni (kk s)) (dd s) (uni (hh s)) (uni (uu s)) ∧
  (poly (out s)).totalDegree = 3 + t.2.length

lemma outP : Primrec out := fst.comp fst
lemma ptsP : Primrec pts := snd.comp fst
lemma aaP : Primrec aa := fst.comp (fst.comp snd)
lemma mmP : Primrec mm := fst.comp (snd.comp (fst.comp snd))
lemma nnP : Primrec nn := snd.comp (snd.comp (fst.comp snd))
lemma ppP : Primrec pp := fst.comp (fst.comp (snd.comp snd))
lemma uuP : Primrec uu := snd.comp (fst.comp (snd.comp snd))
lemma jjP : Primrec jj := fst.comp (snd.comp (snd.comp snd))
lemma kkP : Primrec kk := fst.comp (snd.comp (snd.comp (snd.comp snd)))
lemma hhP : Primrec hh := snd.comp (snd.comp (snd.comp (snd.comp snd)))

lemma srcP : Rep (fun s : W => inputForm (uni (jj s)) (uni (kk s)) (dd s)
    (uni (hh s)) (uni (pp s))) := by
  have z := (Rep.fixed (X 1)).sub (Rep.embed ppP)
  exact (((z.pow (const 3)).add ((Rep.embed jjP).mul (z.pow (const 2)))).add
    ((Rep.embed kkP).mul z)).add ((repDiv ptsP aaP).mul (Rep.embed hhP))

lemma tgtP : Rep (fun s : W => outputForm (uni (jj s)) (uni (kk s)) (dd s)
    (uni (hh s)) (uni (uu s))) := by
  have z := (Rep.fixed (X 1)).add (Rep.embed uuP)
  have h := Rep.embed hhP
  exact ((((repDiv ptsP aaP).mul (z.pow (const 3))).add
    ((Rep.embed kkP).neg.mul (z.pow (const 2)))).add
      (((Rep.embed jjP).mul h).mul z)).add (h.pow (const 2)).neg

lemma checks : PrimrecRel Pass := by
  have zeroR : Rep (fun _ : W => C (0:ℚ)) := Rep.fixed _
  have hi : PrimrecPred (fun s : W => ∀ v ∈ pts s,
      (uni (pp s)).eval (coord (frac (aa s)) (readPt v)) = (readPt v).2) := by
    apply allP ptsP
    exact repEq (repEval (ppP.comp fst) (repCoord snd (aaP.comp fst))) (repSafe (snd.comp snd))
  have hd : Primrec (fun l : L => (poly l).totalDegree) :=
    primrec_exactDeg.of_eq exactDeg_eq_totalDegree
  have hp : Primrec (fun s : W => (pts s).map readPt) := list_map ptsP (readP.comp snd).to₂
  unfold PrimrecRel Pass
  refine PrimrecPred.and (Primrec.eq.comp (hp.comp snd) (snd.comp fst)) ?_
  refine PrimrecPred.and ((repEq (Rep.fracC mmP) zeroR).not.comp snd) ?_
  refine PrimrecPred.and ((repEq (Rep.fracC nnP) zeroR).not.comp snd) ?_
  refine PrimrecPred.and (freeP.comp (hhP.comp snd)) (PrimrecPred.and (hi.comp snd) ?_)
  refine PrimrecPred.and (((Rep.fracC (mmP.comp snd)).mul
    (Rep.shearL (fst.comp fst) (Rep.fracC (aaP.comp snd)))).eq (srcP.comp snd)) ?_
  exact PrimrecPred.and (((Rep.ratL outP).eq ((Rep.fracC nnP).mul tgtP)).comp snd)
    (Primrec.eq.comp (hd.comp (outP.comp snd)) (nat_add.comp (const 3)
      (list_length.comp (snd.comp fst))))

end

-- Search only for verified certificates. The empty list also admits the identity.
section
open HilbertSingularDecisionAux

lemma sound {l q : L} {B : List Pt} {s : W} (hs : Pass (l,B) s) (hn : B.Nodup)
    (ho : out s = q) : Nonempty (Chart l B q) := by
  subst q
  obtain ⟨hb,hm,hN,hf,hi,he,hq,hd⟩ := hs
  have ed : dd s = divisor (frac (aa s)) B.toFinset := by
    unfold dd
    rw [show (pts s).map readPt = B from hb,dEq _ hn]
  rw [ed] at he hq
  refine ⟨⟨frac (aa s),frac (mm s),frac (nn s),uni (pp s),uni (uu s),uni (jj s),
    uni (kk s),uni (hh s),hm,hN,hf,?_,he,hq,hd⟩⟩
  intro v hv
  rw [← show (pts s).map readPt = B from hb] at hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact hi w hw

lemma complete {l q : L} {B : List Pt} (hn : B.Nodup) (w : Chart l B q) :
    ∃ s, Pass (l,B) s := by
  obtain ⟨a,ea⟩ := encodeFrac w.a
  obtain ⟨m,em⟩ := encodeFrac w.m
  obtain ⟨n,en⟩ := encodeFrac w.n
  obtain ⟨p,ep⟩ := encodeUni w.p
  obtain ⟨u,eu⟩ := encodeUni w.u
  obtain ⟨j,ej⟩ := encodeUni w.j
  obtain ⟨k,ek⟩ := encodeUni w.k
  obtain ⟨h,eh⟩ := encodeUni w.h
  let b := B.map fun v => ((v.1.num,v.1.den),(v.2.num,v.2.den))
  have eb : b.map readPt = B := by
    simp [b,readPt,List.map_map,Function.comp_def,mkRatSafe_rat]
  refine ⟨((q,b),(a,m,n),(p,u),j,k,h),?_⟩
  simp only [Pass,out,pts,aa,mm,nn,pp,uu,jj,kk,hh,dd,eb,dEq _ hn,ea,em,en,ep,eu,ej,ek,eh]
  refine ⟨trivial,w.hm,w.hn,w.free,?_,w.src,w.tgt,w.deg⟩
  intro v hv
  exact w.interp _ (eb ▸ List.mem_map_of_mem (f := readPt) hv)

def Accept (t : Inp) (s : W) := (t.2 = [] ∧ out s = t.1) ∨ Pass t s

lemma acceptP : PrimrecRel Accept := by
  unfold PrimrecRel Accept
  exact PrimrecPred.or (PrimrecPred.and (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
    (Primrec.const [])) (Primrec.eq.comp (outP.comp Primrec.snd)
    (Primrec.fst.comp Primrec.fst))) checks

lemma search : ∃ F : Inp →. L, Partrec F ∧ ∀ t, (∃ s, Accept t s) →
    ∃ q ∈ F t, ∃ s, Accept t s ∧ out s = q := by
  classical
  let D := fun n : ℕ => (Encodable.decode (α := W) n).getD default
  have hd : Primrec D := Primrec.option_getD_default.comp Primrec.decode
  let test (t : Inp) (n : ℕ) := if Accept t (D n) then some (out (D n)) else none
  have ht : Primrec₂ test := (Primrec.ite (acceptP.comp Primrec.fst (hd.comp Primrec.snd))
    (Primrec.option_some.comp (outP.comp (hd.comp Primrec.snd))) (Primrec.const none)).to₂
  refine ⟨_,Partrec.rfindOpt ht.to_comp,?_⟩
  intro t h
  obtain ⟨s,hs⟩ := h
  have dom : (Nat.rfindOpt (test t)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    have hd' : D (Encodable.encode s) = s := by
      unfold D
      rw [Encodable.encodek]
      rfl
    refine ⟨Encodable.encode s,out s,?_⟩
    unfold test
    rw [hd',ite_eq_left hs]
    rfl
  have hq := Part.get_mem dom
  refine ⟨_,hq,?_⟩
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hq
  unfold test at hn
  split at hn
  next e => exact ⟨D n,e,(Option.mem_def.mp hn |> Option.some.inj)⟩
  next => simp at hn

lemma solved : ∃ F : Inp →. L, Partrec F ∧ ∀ l B, Abs l → (poly l).totalDegree = 3 →
    Reg (rat l) → (∀ u ∈ B, u ∈ Z l) → B.Nodup →
    ∃ q ∈ F (l,B), Abs q ∧ (poly q).totalDegree = 3 + B.length ∧
      (∀ u, ¬ Bad q u) ∧ Nonempty (Z q ≃ {v : Pt | v ∈ Z l ∧ v ∉ B}) := by
  obtain ⟨F,hF,H⟩ := search
  refine ⟨F,hF,?_⟩
  intro l B ha hd hr hb hn
  have ht : ∃ s, Accept (l,B) s := by
    by_cases he : B = []
    · exact ⟨((l,[]),default),Or.inl ⟨he,rfl⟩⟩
    obtain ⟨q,⟨w⟩⟩ := existsChart l B ha hr hd hb hn he
    obtain ⟨s,hs⟩ := complete hn w
    exact ⟨s,Or.inr hs⟩
  obtain ⟨q,hq,s,hs,e⟩ := H (l,B) ht
  refine ⟨q,hq,?_⟩
  rcases hs with ⟨h,r⟩ | h
  · have he : q = l := e.symm.trans r
    change B = [] at h
    rw [he,h]
    refine ⟨ha,hd,(regRat _).mp hr,?_⟩
    refine ⟨⟨fun v => ⟨v.val,v.property,by simp⟩,
      fun v => ⟨v.val,v.property.1⟩,fun _ => rfl,fun _ => rfl⟩⟩
  obtain ⟨w⟩ := sound h hn e
  exact ⟨absOut w ha,w.deg,(regRat _).mp (regular w hr),points w⟩

end

end CubicPunctureProof
end

noncomputable section

-- Use the canonical function field algebra specialized to elliptic curves.
local instance ellipticFunctionAlgebra (E : WeierstrassCurve (AlgebraicClosure ℚ))
    [E.IsElliptic] : Algebra (AlgebraicClosure ℚ) E.toAffine.FunctionField :=
  inferInstance

theorem Conjectures.CenterManuscripts.PlaneCubicPunctures : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let T := List (ℤ × ℕ × ℕ) × List (ℚ × ℚ); ∃ F : T →. List (ℤ × ℕ × ℕ), Partrec F ∧ ∀ l B, one l → (poly l).totalDegree = 3 → (∀ x y : AlgebraicClosure ℚ, MvPolynomial.aeval ![x,y] (poly l) = 0 → ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0) → (∀ u ∈ B, u ∈ Z l) → B.Nodup → ∃ q ∈ F (l,B), absq q ∧ (poly q).totalDegree = 3 + B.length ∧ (∀ u, ¬ bad q u) ∧ Nonempty (Z q ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B})) := by
  classical
  intro poly Z absq high K par one bad T
  obtain ⟨F,hF,hs⟩ := CubicPunctureProof.solved
  refine ⟨F,hF,?_⟩
  intro l B hl hd hr hb hn
  exact hs l B hl.1 hd (CubicPunctureProof.smoothRat l hr) hb hn

end
