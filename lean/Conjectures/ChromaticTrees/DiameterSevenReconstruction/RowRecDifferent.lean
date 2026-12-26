import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Taylor
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecShape

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ThreeSizes
/-!
# Three doubled sizes

A linear functional on three coefficients annihilates the off-diagonal
columns. Its value on the remaining column is nonzero by a sum of squares.
-/

noncomputable section
open Polynomial
namespace D7.Triples
open D7.Low

def row (y z : ℚ) := cubic (2*y*z*(y+z)) (y^2+4*y*z+z^2) (2*(y+z))

lemma row_identity (y z : ℚ) : X * row y z = lin y^2 * lin z^2 - C (y*z)^2 := by
  simp [row,lin,cubic,map_ofNat]
  ring

def pairs (x y z : ℚ) := x*y + y*z + z*x
def gap (x y z : ℚ) := (y-z)*(z-x)*(x-y)
def tail (s t r : ℚ) := s^2*t^2-2*s^3*r-6*s*t*r+36*r^2

lemma off_factor (x y z : ℚ) (B : Poly)
    (hb : X*B = lin x^2 * lin y^2 * lin z^2 - C (x*y*z)^2) :
    row y z * row x z - B * lin (2*z) =
      C z^2 * lin (2*x) * lin (2*y) * lin z^2 := by
  apply mul_left_cancel₀ (show (X : Poly) ≠ 0 from X_ne_zero)
  rw [mul_sub, ← mul_assoc X B, hb]
  simp [row,lin,cubic,map_ofNat]
  ring

def test (t r : ℚ) (f : Poly) : ℚ :=
  2*r*f.coeff 1 - t*f.coeff 0 - 12*r^2*f.coeff 4

lemma test_add (t r : ℚ) (f g : Poly) :
    test t r (f+g) = test t r f + test t r g := by
  simp only [test, coeff_add]
  ring

lemma test_mul (t r c : ℚ) (f : Poly) :
    test t r (C c * f) = c * test t r f := by
  simp only [test,coeff_C_mul]
  ring

lemma off_zero (x y z : ℚ) (B : Poly)
    (hb : X*B = lin x^2 * lin y^2 * lin z^2 - C (x*y*z)^2) :
    test (pairs x y z) (x*y*z) (row y z * row x z - B * lin (2*z)) = 0 := by
  rw [off_factor _ _ _ _ hb, ← map_pow, mul_assoc (C _), mul_assoc (C _), test_mul]
  have e : lin (2*x)*lin (2*y)*lin z^2 =
      quart (4*x*y*z*z) (2*pairs x y z*z+6*x*y*z) (z^2+4*pairs x y z) (2*(x+y+z)) := by
    simp [lin,quart,pairs,map_ofNat]
    ring
  rw [e]
  apply mul_eq_zero_of_right
  norm_num only [test,quart,coeff_add,coeff_X_mul,coeff_X_mul_zero,coeff_C,coeff_X]
  simp [pairs]
  ring

lemma row_square (t r y z : ℚ) :
    let a := 2*y*z*(y+z)
    let b := y^2+4*y*z+z^2
    let c := 2*(y+z)
    test t r (row y z ^ 2) =
      2*r*(2*a*b)-t*a^2-12*r^2*(c^2+2*b) := by
  have general (a b c : ℚ) : test t r (cubic a b c ^ 2) =
      2*r*(2*a*b)-t*a^2-12*r^2*(c^2+2*b) := by
    have hs : cubic a b c ^ 2 = C (a^2) + X * (C (2*a*b) + X * (C (b^2+2*a*c)
        + X * (C (2*a+2*b*c) + X * (C (c^2+2*b) + X * (C (2*c) + X))))) := by
      simp [cubic,map_ofNat]
      ring
    rw [hs]
    norm_num only [test,coeff_add,coeff_X_mul,coeff_X_mul_zero,coeff_C]
    simp
  exact general _ _ _

def last (x y z : ℚ) : Poly :=
  C (y-z)*row y z^2 + C (z-x)*row x z^2 + C (x-y)*row x y^2

theorem diagonal (x y z : ℚ) :
    test (pairs x y z) (x*y*z) (last x y z) =
      4*gap x y z*tail (x+y+z) (pairs x y z) (x*y*z) := by
  simp only [last,test_add,test_mul,row_square,gap,tail,pairs]
  ring

theorem squares (x y z : ℚ) :
    let s := x+y+z
    let t := pairs x y z
    let r := x*y*z
    3*tail s t r =
      s^2 * ((x*y-y*z)^2+(y*z-z*x)^2+(z*x-x*y)^2) + (s*t-9*r)^2 + 27*r^2 := by
  dsimp only [tail,pairs]
  ring

lemma tail_pos {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    0 < tail (x+y+z) (pairs x y z) (x*y*z) := by
  have e := squares x y z
  dsimp only at e
  have h : 0 < 3 * tail (x+y+z) (pairs x y z) (x*y*z) := by
    rw [e]
    positivity
  linarith

theorem no_relation {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (B : Poly) (hb : X*B = lin x^2 * lin y^2 * lin z^2 - C (x*y*z)^2)
    (a b c d : ℚ) (hd : d ≠ 0)
    (h : C a * (row y z * row x z - B * lin (2*z)) +
         C b * (row y z * row x y - B * lin (2*y)) +
         C c * (row x z * row x y - B * lin (2*x)) + C d * last x y z = 0) : False := by
  have sy (m n : ℚ) : row m n = row n m := by
    simp [row,cubic,map_ofNat]
    ring
  have h1 := off_zero x y z B hb
  have h2 := off_zero x z y B (by rw [hb]; simp; ring)
  have h3 := off_zero y z x B (by rw [hb]; simp; ring)
  rw [show pairs x z y = pairs x y z by unfold pairs; ring,
      show x*z*y=x*y*z by ring, sy z y] at h2
  rw [show pairs y z x = pairs x y z by unfold pairs; ring,
      show y*z*x=x*y*z by ring, sy z x, sy y x] at h3
  have obs := congrArg (test (pairs x y z) (x*y*z)) h
  have h0 : test (pairs x y z) (x*y*z) 0 = 0 := by simp [test]
  simp only [test_add,test_mul,h1,h2,h3,mul_zero,zero_add,diagonal,h0] at obs
  have hg : gap x y z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hyz) (sub_ne_zero.mpr hzx)) (sub_ne_zero.mpr hxy)
  exact (mul_ne_zero hd (mul_ne_zero (mul_ne_zero (by norm_num) hg)
    (tail_pos hx hy hz).ne')) obs

end D7.Triples
end

-- Original module D7.RowRecTriple
/-!
# The three-size profile

Two moments determine the diagonal coefficients up to scale. The off-
diagonal terms of the product identity supply precisely the three columns
of the existing coefficient test.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {x y z : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma Obstruction.triple_sum (e : Obstruction L 2 2 f g c T)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : L.toFinset={x,y,z})
    (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) :
    T = C (f x*g y+f y*g x)*lin z^2 + C (f x*g z+f z*g x)*lin y^2 +
      C (f y*g z+f z*g y)*lin x^2 := by
  have hW := triple_column (L:=L+L) (k:=2+2) hxy hxz hyz
    (by rw [Multiset.toFinset_add,Finset.union_idempotent,hs])
    (by rw [Multiset.count_add,hx]) (by rw [Multiset.count_add,hy])
    (by rw [Multiset.count_add,hz]) c
  apply mul_left_cancel₀ (base_monic L).ne_zero
  rw [e.total,hW,triple_column hxy hxz hyz hs hx hy hz f,
    triple_column hxy hxz hyz hs hx hy hz g,triple_base hxy hxz hyz hs hx hy hz,
    eq_neg_of_add_eq_zero_left (e.cancel (p:=x) (by omega)),
    eq_neg_of_add_eq_zero_left (e.cancel (p:=y) (by omega)),
    eq_neg_of_add_eq_zero_left (e.cancel (p:=z) (by omega))]
  simp only [map_neg,map_mul,map_add]
  ring

lemma Obstruction.diagonal_values (e : Obstruction L 2 2 f g c T)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (ha : active L c={x,y,z}) (hs : L.toFinset={x,y,z})
    (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) :
    ∃ d : ℚ, d≠0 ∧ f x*g x=d*((y:ℚ)-z) ∧ f y*g y=d*((z:ℚ)-x) ∧
      f z*g z=d*((x:ℚ)-y) := by
  have hn : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
  have card := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  rw [hs,Finset.sum_insert hn,Finset.sum_pair hyz,hx,hy,hz] at card
  have e₀ := e.moments 0 (by omega)
  have e₁ := e.moments 1 (by omega)
  simp only [atInfinity,hs,Finset.sum_insert hn,Finset.sum_pair hyz,pow_zero,one_mul,pow_one]
    at e₀ e₁
  have dx := e.cancel (p:=x) (by omega)
  have dy := e.cancel (p:=y) (by omega)
  have dz := e.cancel (p:=z) (by omega)
  have ne := (active_mem.mp (show x ∈ active L c by rw [ha]; simp)).2
  have h : (y:ℚ)-z≠0 := sub_ne_zero.mpr (Nat.cast_injective.ne hyz)
  refine ⟨-c x/((y:ℚ)-z),div_ne_zero (neg_ne_zero.mpr ne) h,?_,?_,?_⟩
  · rw [div_mul_cancel₀ _ h]
    linear_combination dx
  · field_simp
    linear_combination ((y:ℚ)-z)*dy-e₁+(z:ℚ)*e₀
  · field_simp
    linear_combination ((y:ℚ)-z)*dz+e₁-(y:ℚ)*e₀

lemma row_div (x y : ℕ) : (lin x^2 * lin y^2).divX = Triples.row x y := by
  apply mul_left_cancel₀ (show (X : Poly)≠0 from X_ne_zero)
  rw [mul_comm X,undiv,Triples.row_identity,lin,lin,eval_mul,eval_pow,eval_pow,eval_add,eval_add,
    eval_X,zero_add,zero_add,eval_C,eval_C,←mul_pow (x:ℚ) (y:ℚ),map_pow]
  rfl

lemma square_div (x : ℕ) : (lin x^2).divX = Low.lin (2*x) := by
  apply mul_right_cancel₀ (show (X : Poly)≠0 from X_ne_zero)
  rw [undiv]
  simp [lin,Low.lin,eval_pow,map_ofNat]
  ring

lemma triple_div (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : L.toFinset={x,y,z})
    (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) (f : ℕ → ℚ) :
    (column L 2 f).divX = C (f x)*Triples.row y z + C (f y)*Triples.row x z +
      C (f z)*Triples.row x y := by
  rw [triple_column hxy hxz hyz hs hx hy hz f,divX_add,divX_add,divX_C_mul,divX_C_mul,
    divX_C_mul,row_div,row_div,row_div]

lemma triple_relation (x y z e₁ e₂ e₃ f₁ f₂ f₃ d : ℚ) (B : Poly)
    (h₁ : e₁*f₁=d*(y-z)) (h₂ : e₂*f₂=d*(z-x)) (h₃ : e₃*f₃=d*(x-y))
    (cross : B * (C (e₁*f₂+e₂*f₁)*Low.lin (2*z) + C (e₁*f₃+e₃*f₁)*Low.lin (2*y) +
        C (e₂*f₃+e₃*f₂)*Low.lin (2*x)) =
      (C e₁*Triples.row y z + C e₂*Triples.row x z + C e₃*Triples.row x y) *
      (C f₁*Triples.row y z + C f₂*Triples.row x z + C f₃*Triples.row x y)) :
    C (e₁*f₂+e₂*f₁)*(Triples.row y z * Triples.row x z - B * Low.lin (2*z)) +
    C (e₁*f₃+e₃*f₁)*(Triples.row y z * Triples.row x y - B * Low.lin (2*y)) +
    C (e₂*f₃+e₃*f₂)*(Triples.row x z * Triples.row x y - B * Low.lin (2*x)) +
    C d * Triples.last x y z = 0 := by
  have a := congrArg (C : ℚ →+* Poly) h₁
  have b := congrArg (C : ℚ →+* Poly) h₂
  have c := congrArg (C : ℚ →+* Poly) h₃
  simp only [Triples.last,map_add,map_mul] at a b c cross ⊢
  linear_combination -cross - Triples.row y z^2*a - Triples.row x z^2*b - Triples.row x y^2*c

theorem Obstruction.not_triple (e : Obstruction L 2 2 f g c T) :
    ¬TripleShape L 2 2 c := by
  rintro ⟨x,y,z,hxy,hxz,hyz,ha,hs,hx,hy,hz,_,_⟩
  obtain ⟨d,hd,dx,dy,dz⟩ := e.diagonal_values hxy hxz hyz ha hs hx hy hz
  have exp := e.cross
  rw [e.triple_sum hxy hxz hyz hs hx hy hz,divX_add,divX_add,divX_C_mul,divX_C_mul,
    divX_C_mul,square_div,square_div,square_div,triple_div hxy hxz hyz hs hx hy hz,
    triple_div hxy hxz hyz hs hx hy hz] at exp
  have hb : X*(base L).divX=Low.lin x^2*Low.lin y^2*Low.lin z^2-C ((x:ℚ)*y*z)^2 := by
    rw [mul_comm,undiv,triple_base hxy hxz hyz hs hx hy hz]
    simp [lin,Low.lin,eval_mul,eval_pow,mul_pow]
  have pos (p : ℕ) (h : p ∈ L.toFinset) : 0<(p:ℚ) :=
    Nat.cast_pos.mpr (e.positive p (Multiset.mem_toFinset.mp h))
  exact Triples.no_relation (pos x (by rw [hs]; simp)) (pos y (by rw [hs]; simp))
    (pos z (by rw [hs]; simp)) (Nat.cast_injective.ne hxy) (Nat.cast_injective.ne hyz)
    (Nat.cast_injective.ne hxz.symm) _ hb _ _ _ d hd
    (triple_relation _ _ _ _ _ _ _ _ _ _ _ dx dy dz exp)

end D7.RowRec
end

-- Original module D7.Reversed
/-!
# The reversed polynomial for two equally repeated sizes

Work over any field of characteristic zero, so the parameter z is
allowed to be a rational function in the direction variables.
-/

noncomputable section
open Polynomial
namespace D7.Reversed
variable {K : Type*} [Field K]

def line (x : K) := 1 + X * C x

lemma binom (x : K) (n k : ℕ) :
    ((line x)^n).coeff k = (n.choose k : K)*x^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, line, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_C]
    cases k with
    | zero =>
      rw [coeff_mul_X_zero,zero_mul,add_zero]
      exact (ih 0).trans (by simp)
    | succ k =>
      rw [coeff_mul_X]
      change (line x ^ n).coeff (k+1)+(line x ^ n).coeff k*x = _
      rw [ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

lemma choose_three [CharZero K] (n : ℕ) :
    (n.choose 3 : K) = (n:K)*(n-1)*(n-2)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ n 2,Nat.cast_add,Nat.cast_choose_two,Nat.cast_succ,ih]
    ring

def U (x y z : K) (l : ℕ) :=
  line x * line y^l + C z * line y * line x^l - C (x*y^l+z*y*x^l)*X^(l+1)
def V (x y z : K) (l : ℕ) :=
  C z * line y^l - line x^l - C (z*y^l-x^l)*X^l
def rem (x y z : K) (l : ℕ) :=
  U x y z l * V x y z l -
    C (z^2-1)*(line x^l*line y^l - C ((x*y)^l)*X^(2*l))

def bare (x y z : K) (l : ℕ) :=
  C z * (line x * line y^(2*l) - line y * line x^(2*l)) +
  X * (C (y*z^2-x) * (line x^l * line y^l))

lemma trimmed (x y z : K) (l : ℕ) :
    rem x y z l = bare x y z l -
      X^l * (C (z*y^l-x^l) * (line x * line y^l + C z * line y * line x^l))
      + X^(l+1) * (-C (x*y^l+z*y*x^l) * V x y z l)
      + X^(2*l) * (C (z^2-1) * C ((x*y)^l)) := by
  unfold rem U V bare
  rw [Nat.mul_comm 2 l]
  simp [line, pow_mul]
  ring

lemma low (x y z : K) {l i : ℕ} (hi : i<l) :
    (rem x y z l).coeff i = (bare x y z l).coeff i := by
  rw [trimmed]
  simp only [coeff_add,coeff_sub,coeff_X_pow_mul', ite_eq_right (by omega : ¬ l ≤ i),
    ite_eq_right (by omega : ¬ l+1 ≤ i), ite_eq_right (by omega : ¬ 2*l ≤ i),add_zero,sub_zero]

lemma boundary (x y z : K) {l : ℕ} (hl : 0<l) :
    (rem x y z l).coeff l =
      (bare x y z l).coeff l - (z*y^l-x^l)*(1+z) := by
  rw [trimmed]
  simp only [coeff_add,coeff_sub,coeff_X_pow_mul', ite_eq_left (Nat.le_refl l),
    ite_eq_right (by omega : ¬ l+1 ≤ l), ite_eq_right (by omega : ¬ 2*l ≤ l),Nat.sub_self, add_zero,coeff_C_mul]
  simp [coeff_zero_eq_eval_zero,line]

lemma line_step (x : K) (p : K[X]) (k : ℕ) :
    (line x * p).coeff (k+1) = p.coeff (k+1) + x * p.coeff k := by
  rw [line,add_mul,one_mul, mul_assoc,coeff_add,coeff_X_mul,coeff_C_mul]

lemma read_bare (x y z : K) (l k : ℕ) :
    (bare x y z l).coeff (k+1) =
      z * (((2*l).choose (k+1) : K) * (y^(k+1)-x^(k+1)) +
           ((2*l).choose k : K) * (x*y^k-y*x^k)) +
      (y*z^2-x)*(line x^l*line y^l).coeff k := by
  rw [bare,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul,coeff_sub,line_step,line_step]
  simp only [binom]
  ring

lemma middle_one (x y : K) (l : ℕ) :
    (line x^l * line y^l).coeff 1 = l*x+l*y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (line x^l).coeff i*(line y^l).coeff j)]
  norm_num [Finset.sum_range_succ,binom]
  ring

lemma middle_two [CharZero K] (x y : K) (l : ℕ) :
    (line x^l * line y^l).coeff 2 =
      (l:K)*(l-1)/2*(x^2+y^2) + (l:K)^2*x*y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (line x^l).coeff i*(line y^l).coeff j)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [binom,Nat.cast_choose_two]
  ring

end D7.Reversed
end

-- Original module D7.TwoSizes
/-!
# The two-size exclusion for all multiplicities

For multiplicities two and three we use the quadratic resultant.
Every larger multiplicity is handled by one symbolic identity.
-/

noncomputable section
open Polynomial
namespace D7.Reversed
variable {K : Type*} [Field K]

def resultant (a b c d e f : K) : K :=
  (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

lemma common_root {a b c d e f z : K} (h : a*z^2+b*z+c=0)
    (g : d*z^2+e*z+f=0) : resultant a b c d e f = 0 := by
  have hc : c = -(a*z^2+b*z) := by linear_combination h
  have hf : f = -(d*z^2+e*z) := by linear_combination g
  rw [hc,hf,resultant]
  ring

lemma first_coefficient (x y z : K) (l : ℕ) (hl : 2 ≤ l) :
    (rem x y z l).coeff 1 = y*z^2+(2*(l:K)-1)*(y-x)*z + (-x) := by
  rw [low _ _ _ (by omega : 1<l), read_bare x y z l 0]
  simp [coeff_zero_eq_eval_zero,line]
  ring

variable [CharZero K]

lemma exclude_two (x y z : K) (hx : x≠0) (hy : y≠0) (hxy : x≠y)
    (h : rem x y z 2 = 0) : False := by
  have a : y*z^2 + (3*(y-x))*z+(-x) = 0 := by
    have e := first_coefficient x y z 2 le_rfl
    rw [h,coeff_zero] at e
    push_cast at e
    linear_combination -e
  have b : (2*x*y+y^2)*z^2+(5*y^2-5*x^2)*z+(-2*x*y-x^2)=0 := by
    have e := congrArg (fun p : K[X] => p.coeff 2) h
    change (rem x y z 2).coeff 2 = _ at e
    rw [boundary _ _ _ (by decide : 0<2), read_bare x y z 2 1, middle_one] at e
    norm_num [Nat.choose] at e
    linear_combination e
  have res := common_root a b
  have val : 2*x*y*(x-y)^4 = 0 := by
    unfold resultant at res
    linear_combination res
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)
    (pow_ne_zero _ (sub_ne_zero.mpr hxy)) val

lemma exclude_three (x y z : K) (hx : x≠0) (hy : y≠0) (hxy : x≠y)
    (h : rem x y z 3 = 0) : False := by
  have a : y*z^2+(5*(y-x))*z+(-x)=0 := by
    have e := first_coefficient x y z 3 (by decide)
    rw [h,coeff_zero] at e
    push_cast at e
    linear_combination -e
  have b : (3*x^2*y+9*x*y^2+2*y^3)*z^2+
      (15*x*y^2+19*y^3-15*x^2*y-19*x^3)*z+(-3*x*y^2-9*x^2*y-2*x^3)=0 := by
    have e := congrArg (fun p : K[X] => p.coeff 3) h
    change (rem x y z 3).coeff 3 = _ at e
    rw [boundary _ _ _ (by decide : 0<3),read_bare x y z 3 2,middle_two] at e
    norm_num [Nat.choose] at e
    linear_combination e
  have res := common_root a b
  have val : -36*x*y*(x-y)^6 = 0 := by
    unfold resultant at res
    linear_combination res
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)
    (pow_ne_zero _ (sub_ne_zero.mpr hxy)) val

lemma exclude_large (x y z : K) (l : ℕ) (hl : 4≤l) (hxy : x≠y) (hz : z≠0)
    (h : rem x y z l = 0) : False := by
  have a := first_coefficient x y z l (by omega)
  have b := read_bare x y z l 2
  rw [← low x y z (show 2+1<l by omega), h, coeff_zero,middle_two,choose_three,
    Nat.cast_choose_two] at b
  rw [h,coeff_zero] at a
  push_cast at b
  have bad : (l:K)*(l-1)*(2*l-1)*z*(x-y)^3 = 0 := by
    linear_combination 6*b-6*((l:K)*((l:K)-1)/2*(x^2+y^2)+(l:K)^2*x*y)*a
  have h1 : (l:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (l:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : l≠1))
  have h3 : 2*(l:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : 2*l≠1))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) hz)
    (pow_ne_zero _ (sub_ne_zero.mpr hxy)) bad

theorem exclude (x y z : K) (l : ℕ) (hl : 2 ≤ l) (hx : x≠0) (hy : y≠0)
    (hxy : x≠y) (hz : z≠0) : rem x y z l ≠ 0 := by
  intro h
  rcases (show l=2 ∨ l=3 ∨ 4≤l by omega) with rfl | rfl | h4
  · exact exclude_two x y z hx hy hxy h
  · exact exclude_three x y z hx hy hxy h
  · exact exclude_large x y z l h4 hxy hz h

end D7.Reversed
end

-- Original module D7.RowRecPairShape
/-!
# The two-size case in the original variable

The diagonal terms cancel identically. The two off-diagonal terms
give a linear polynomial; deleting its constant leaves one scalar.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l x y : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma Obstruction.pair_sum (e : Obstruction L j l f g c T)
    (ne : x≠y) (hs : L.toFinset={x,y}) (hx : L.count x=l) (hy : L.count y=l)
    (hl : j+1=l) :
    T = C (f x*g y)*lin x + C (f y*g x)*lin y := by
  have hW := pair_column (L:=L+L) (l:=l+l) ne
    (by rw [Multiset.toFinset_add,Finset.union_idempotent,hs])
    (by rw [Multiset.count_add,hx]) (by rw [Multiset.count_add,hy])
    (show j+l≤l+l by omega) c
  have hc₁ := eq_neg_of_add_eq_zero_left (e.cancel (p:=x) (by have := e.start; omega))
  have hc₂ := eq_neg_of_add_eq_zero_left (e.cancel (p:=y) (by have := e.start; omega))
  apply mul_left_cancel₀ (base_monic L).ne_zero
  rw [e.total,pair_column ne hs hx hy e.order,pair_column ne hs hx hy le_rfl,hW,
    pair_base ne hs hx hy,show l+l-(j+l)=1 by omega,show l-j=1 by omega, Nat.sub_self,
    hc₁,hc₂,pow_add,pow_add]
  simp only [map_neg,map_mul]
  ring

def firstPair (x y z : ℚ) (l : ℕ) : Poly :=
  Low.lin x*Low.lin y^l+C z*Low.lin y*Low.lin x^l

def secondPair (x y z : ℚ) (l : ℕ) : Poly := C z*Low.lin y^l-Low.lin x^l

def pairEquation (x y z : ℚ) (l : ℕ) : Prop :=
  (Low.lin x^l*Low.lin y^l-C ((x*y)^l))*C (z^2-1)*X =
    (firstPair x y z l - C (x*y^l+z*y*x^l)) *
    (secondPair x y z l - C (z*y^l-x^l))

lemma normalize_pair (x y z a b : ℚ) (l : ℕ) (ha : a≠0) (hb : b≠0)
    (cross : (Low.lin x^l*Low.lin y^l).divX *
      (C (a*(-b))*Low.lin x+C ((z*a)*(z*b))*Low.lin y).divX =
      (C a*(Low.lin x*Low.lin y^l)+C (z*a)*(Low.lin y*Low.lin x^l)).divX *
      (C (z*b)*Low.lin y^l+C (-b)*Low.lin x^l).divX) :
    pairEquation x y z l := by
  have h := cross_raw cross
  simp only [Low.lin,eval_mul,eval_add,eval_pow,eval_X,eval_C,zero_add] at h
  unfold pairEquation firstPair secondPair Low.lin
  apply mul_left_cancel₀ (C_eq_zero.not.mpr (mul_ne_zero ha hb) : (C (a*b):Poly) ≠ 0)
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_one,mul_pow] at h ⊢
  linear_combination h

lemma Obstruction.pair_equation (e : Obstruction L j l f g c T)
    (ne : x≠y) (ha : active L c={x,y}) (hs : L.toFinset={x,y})
    (hx : L.count x=l) (hy : L.count y=l) (hl : j+1=l) :
    ∃ z : ℚ, z≠0 ∧ pairEquation x y z l := by
  have hj := e.start
  have ex := e.cancel (p:=x) (by omega)
  have ey := e.cancel (p:=y) (by omega)
  have nzx := (active_mem.mp (show x ∈ active L c by rw [ha]; simp)).2
  have nzy := (active_mem.mp (show y ∈ active L c by rw [ha]; simp)).2
  have hfx : f x≠0 := fun h => nzx (by simpa [h] using ex)
  have hfy : f y≠0 := fun h => nzy (by simpa [h] using ey)
  have hgy : g y≠0 := fun h => nzy (by simpa [h] using ey)
  let z := f y/f x
  have hfy' : f y = z*f x := (div_mul_cancel₀ _ hfx).symm
  have hgx : g x = z*(-g y) := by
    have hc := e.opposite ne ha
    unfold z
    field_simp
    linear_combination ex+ey-hc
  refine ⟨z,div_ne_zero hfy hfx,?_⟩
  apply normalize_pair x y z (f x) (-g y) l hfx (neg_ne_zero.mpr hgy)
  have h := e.cross
  rw [e.pair_sum ne hs hx hy hl,pair_base ne hs hx hy,pair_column ne hs hx hy e.order,
    pair_column ne hs hx hy le_rfl,show l-j=1 by omega,Nat.sub_self,pow_one,pow_one,
    pow_zero,pow_zero,one_mul,one_mul,hfy',hgx] at h
  rw [neg_neg]
  exact h

end D7.RowRec
end

-- Original module D7.RowRecPairReverse
/-!
# Passing to the reversed variable for two equal multiplicities

The substitutions are made at nonzero rational points. The resulting
polynomial identity holds everywhere by infinitude.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma reverse_line (x t : ℚ) (ht : t≠0) :
    eval t (Reversed.line x)=t*eval t⁻¹ (Low.lin x) := by
  simp [Reversed.line,Low.lin,eval_mul,ht,mul_add]
  exact mul_comm _ _

lemma reverse_first (x y z t : ℚ) (l : ℕ) (ht : t≠0) :
    eval t (Reversed.U x y z l) =
      t^(l+1)*eval t⁻¹ (firstPair x y z l - C (x*y^l+z*y*x^l)) := by
  simp only [Reversed.U,firstPair,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    reverse_line _ _ ht,mul_pow,pow_succ]
  ring

lemma reverse_second (x y z t : ℚ) (l : ℕ) (ht : t≠0) :
    eval t (Reversed.V x y z l) =
      t^l*eval t⁻¹ (secondPair x y z l - C (z*y^l-x^l)) := by
  simp only [Reversed.V,secondPair,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    reverse_line _ _ ht,mul_pow]
  ring

lemma reverse_size (x y t : ℚ) (l : ℕ) (ht : t≠0) :
    eval t (Reversed.line x^l*Reversed.line y^l-C ((x*y)^l)*X^(2*l)) =
      t^(2*l)*eval t⁻¹ (Low.lin x^l*Low.lin y^l-C ((x*y)^l)) := by
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,reverse_line _ _ ht,mul_pow,
    two_mul,pow_add]
  ring

lemma reverse_pair {x y z : ℚ} {l : ℕ} (h : pairEquation x y z l) :
    Reversed.rem x y z l = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
  intro t ht
  change t≠0 at ht
  change eval t (Reversed.rem _ _ _ _) = eval t 0
  rw [Reversed.rem,eval_sub,eval_mul,reverse_first _ _ _ _ _ ht,
    reverse_second _ _ _ _ _ ht,eval_mul,eval_C,reverse_size _ _ _ _ ht,
    eval_zero,mul_mul_mul_comm,←pow_add,show l+1+l=2*l+1 by omega,pow_succ,
    ←eval_mul]
  unfold pairEquation at h
  rw [←h,eval_mul,eval_mul,eval_C,eval_X]
  field_simp
  ring

theorem Obstruction.not_pair {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}
    (e : Obstruction L j l f g c T) : ¬PairShape L j l c := by
  rintro ⟨x,y,hxy,ha,hs,hx,hy,hl⟩
  obtain ⟨z,hz,eq⟩ := e.pair_equation hxy ha hs hx hy hl
  have px := e.positive x (Multiset.mem_toFinset.mp (by rw [hs]; simp))
  have py := e.positive y (Multiset.mem_toFinset.mp (by rw [hs]; simp))
  exact Reversed.exclude (x:ℚ) (y:ℚ) z l e.at_least_two
    (Nat.cast_ne_zero.mpr px.ne') (Nat.cast_ne_zero.mpr py.ne')
    (Nat.cast_injective.ne hxy) hz (reverse_pair eq)

end D7.RowRec
end

-- Original module D7.RowRecEqual
/-!
# Identical nonconstant profiles with a repeated size

A single equation in the formal coordinates, together with the unordered
pair at each singleton size, determines the two sides up to interchange.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B U V : Side}

lemma G_nonzero (h : 0<A.card) : G labels A≠0 := by
  intro hz
  let z : ℕ → ℚ := fun _ => 0
  have hg : G (direction z) A=0 := by rw [←labels_G,hz,Polynomial.map_zero]
  have h₀ := trim_base z A
  rw [trim_G,hg,zero_comp,jet_zero] at h₀
  exact base_trim_ne (L:=profile A) (by rw [profile_card]; exact h) h₀.symm

lemma mixed_of_profile (non : nonconstant A) (rep : ∃ p, 1<(profile A).count p) :
    Mixed (profile A) :=
  ⟨fun p => by rw [profile_card]; exact group_lt non p,rep⟩

lemma nonconstant_of_mixed (mix : Mixed (profile A)) : nonconstant A := by
  obtain ⟨p,hp⟩ := mix.2
  have hm := Multiset.count_pos.mp (show 0<(profile A).count p by omega)
  have h := (mix.1 p).ne
  rw [ne_eq,Multiset.count_eq_card] at h
  push Not at h
  exact ⟨p,hm,h⟩

theorem no_obstruction {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}
    (e : Obstruction L j l f g c T) : False := by
  rcases e.shape with hp|ht
  · exact e.not_pair hp
  · have equal : j=2 ∧ l=2 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hj,hl⟩ := ht
      exact ⟨hj,hl⟩
    obtain ⟨rfl,rfl⟩ := equal
    exact e.not_triple ht

lemma EqualData.remaining (e : EqualData A B U V) (h : A=U) : B=V := by
  have mix : Mixed (profile B) := e.equalB ▸ e.mixed
  apply formal_repeated (e.equalB.symm.trans e.equalV) (nonconstant_of_mixed mix) mix.2
  have hG := e.productEq
  rw [←h] at hG
  exact mul_left_cancel₀ (G_nonzero (by rw [←profile_card]; exact e.mixed.pos)) hG

theorem EqualData.recover (e : EqualData A B U V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases hu : A=U
  · exact Or.inl ⟨hu,e.remaining hu⟩
  by_cases hv : A=V
  · exact Or.inr ⟨hv,e.swap.remaining hv⟩
  obtain ⟨_,_,_,_,_,_,bad⟩ := obstruction_exists e hu hv
  exact False.elim (no_obstruction bad)

/-- Same size profile on all four sides. Only the rows at sizes occurring
exactly once on each side are known across the two sides. -/
theorem equal_profiles (hB : profile A=profile B) (hU : profile A=profile U)
    (hV : profile A=profile V) (pos : ∀ p ∈ profile A, 0<p)
    (non : nonconstant A) (rep : ∃ p, 1<(profile A).count p)
    (singleton : ∀ p, (profile A).count p=1 → group (A+B) p=group (U+V) p)
    (eq : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) :=
  EqualData.recover ⟨hB,hU,hV,pos,mixed_of_profile non rep,singleton,eq⟩

end D7.RowRec
end

-- Original module D7.RowRecUnion
/-!
# A known union of rows, including the all-single profile

Here the combined untransformed product is known exactly. In particular
the argument does not need a repeated size or even distinct sizes.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B U V : Side} {z : ℕ → ℚ} {j l : ℕ}

lemma actual_lead_ne (same : profile A=profile U) (first : First z A U j) :
    column (profile A) j (entries z A U j) ≠ 0 := by
  obtain ⟨hj,low,p,hp⟩ := first
  intro h
  exact mul_ne_zero (scalar_ne hj) hp (column_zero hj (entries_support same low) h p)

lemma proper_difference {P U : Poly} (hp : eval 0 P ≠ 0) (hu : U≠0)
    (less : U.natDegree < P.natDegree) :
    C (eval 0 P)*U-C (eval 0 U)*P ≠ 0 := by
  intro h
  have h₀ := eq_zero_of_dvd_of_natDegree_lt
    (show P ∣ C (eval 0 P)*U by rw [sub_eq_zero.mp h]; exact dvd_mul_left _ _)
    ((natDegree_C_mul_le _ _).trans_lt less)
  exact mul_ne_zero (C_eq_zero.not.mpr hp) hu h₀

lemma union_contradiction (hU : profile A=profile U) (hV : profile A=profile V)
    (pool : A+B=U+V) (pos : ∀ p ∈ profile A, 0<p)
    (eq : G labels A*G labels B=G labels U*G labels V)
    (hj : First z A U j) (hl : First z A V l) : False := by
  have hu := jet_before hU hj.2.1
  have hv := jet_before hV hl.2.1
  have hP := (base_monic (profile A)).ne_zero
  have hb := before_identity z A B U V
  rw [pool,sub_self,zero_add] at hb
  have hs : Before (j+l) (sumChange z A B U V) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      have h := congrArg (jet i) hb
      have low : Before i (sumChange z A B U V) := fun k hk => ih k hk (hk.trans lt)
      rw [jet_start low,jet_base,jet_mul_lt hu hv lt] at h
      exact (mul_eq_zero.mp h).resolve_left hP
  have he : trim z (input z A)*trim z (sumChange z A B U V) =
      trim z (input z A-input z U)*trim z (input z A-input z V) := by
    rw [sumChange,trim_sub,trim_add,trim_add,trim_sub,trim_sub]
    linear_combination trim_product z eq
  have a := congrArg (jet (j+l)) he
  have b := congrArg (jet (j+l)) hb
  rw [jet_start (trim_before z hs),trim_base,trim_first z hs,
    jet_mul_eq (trim_before z hu) (trim_before z hv),trim_first z hu,trim_first z hv,
    normalized_jet hU hj.1 hj.2.1,normalized_jet hV hl.1 hl.2.1] at a
  rw [jet_start hs,jet_base,jet_mul_eq hu hv,normalized_jet hU hj.1 hj.2.1,
    normalized_jet hV hl.1 hl.2.1] at b
  have len : 0 < (profile A).card := by
    obtain ⟨p,hp⟩ := hj.2.2
    have hi : j ≤ (profile A).count p := le_of_not_gt (fun h => hp (short_change hU hj.2.1 h))
    exact hj.1.trans_le (hi.trans (Multiset.count_le_card _ _))
  have hz := base_at_zero pos
  exact mul_ne_zero
    (proper_difference hz (actual_lead_ne hU hj) (column_strict len hj.1 (entries_support hU hj.2.1)))
    (proper_difference hz (actual_lead_ne hV hl) (column_strict len hl.1 (entries_support hV hl.2.1)))
    (cross_factor a b)

theorem known_union (hU : profile A=profile U) (hV : profile A=profile V)
    (pool : A+B=U+V) (pos : ∀ p ∈ profile A, 0<p)
    (eq : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases hu : A=U
  · rw [hu] at pool
    exact Or.inl ⟨hu,add_left_cancel pool⟩
  by_cases hv : A=V
  · rw [hv,add_comm U V] at pool
    exact Or.inr ⟨hv,add_left_cancel pool⟩
  obtain ⟨z,h₁,h₂⟩ := curve_detects hu hv
  obtain ⟨_,hj⟩ := input_diff hU h₁
  obtain ⟨_,hl⟩ := input_diff hV h₂
  exact False.elim (union_contradiction hU hV pool pos eq hj hl)

/-- The singleton and repeated-size cases together. -/
theorem equal_nonconstant (hB : profile A=profile B) (hU : profile A=profile U)
    (hV : profile A=profile V) (pos : ∀ p ∈ profile A, 0<p)
    (non : nonconstant A)
    (singleton : ∀ p, (profile A).count p=1 → group (A+B) p=group (U+V) p)
    (eq : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases h : ∃ p, 1<(profile A).count p
  · exact equal_profiles hB hU hV pos non h singleton eq
  apply known_union hU hV _ pos eq
  apply groups_injective
  intro p
  have hl : (profile A).count p ≤ 1 := le_of_not_gt (fun hp => h ⟨p,hp⟩)
  rcases eq_or_lt_of_le hl with he|he
  · exact singleton p he
  · have hp : (profile A).count p=0 := by omega
    have h₁ : (group (A+B) p).card=0 := by
      rw [group_card,profile_add,←hB,Multiset.count_add,hp]
    have h₂ : (group (U+V) p).card=0 := by
      rw [group_card,profile_add,←hU,←hV,Multiset.count_add,hp]
    rw [Multiset.card_eq_zero.mp h₁,Multiset.card_eq_zero.mp h₂]

end D7.RowRec
end

-- Original module D7.RowRecDifferent
/-!
# Different profiles: obtaining the first order from actual rows

A uniform bound on the degree of the input shows that moments below the
length of the shorter side already suffice for its whole G polynomial.
The alternative is a least order h, common to all rational directions.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma formal_G_ext {A U : Side} (h : ∀ x : ℕ → ℚ, G x A=G x U) : G labels A=G labels U := by
  ext1
  apply Finsupp.ext
  intro i
  apply MvPolynomial.funext
  intro x
  have e : (MvPolynomial.eval x) ∘ labels = x := funext fun _ => MvPolynomial.eval_X _
  rw [←coeff_map,←coeff_map,specialize_G,specialize_G,e,h]

lemma G_from_jets {A U : Side} {z : ℕ → ℚ}
    (same : profile A=profile U) (low : earlier z A U A.card) :
    G (direction z) A=G (direction z) U := by
  have hs : A.card=U.card := by rw [←profile_card,←profile_card U,same]
  rw [G,G]
  congr 1
  change (input z A).divX=(input z U).divX
  ext i j
  rw [←jet_coeff,←jet_coeff,jet_div,jet_div]
  rcases lt_or_ge j A.card with lt|ge
  · have hh := jet_before same low j lt
    rw [jet_sub,sub_eq_zero] at hh
    rw [hh]
  · rw [high_div_zero z A ge,high_div_zero z U (by omega)]

theorem G_from_lower {A U : Side} (same : profile A=profile U)
    (low : ∀ z, earlier z A U A.card) : G labels A=G labels U := by
  apply formal_G_ext
  intro x
  let z := fun i => x i-1
  have he : (evalRingHom (1:ℚ)) ∘ direction z=x := by
    funext i
    change eval 1 (direction z i)=_
    simp [direction,displacement,eval_mul,z]
  have h := congrArg (Polynomial.map (evalRingHom 1)) (G_from_jets same (low z))
  rwa [specialize_G,specialize_G,he] at h

structure DifferentData (A B U V : Side) : Prop where
  left : profile A=profile U
  right : profile B=profile V
  distinct : profile A≠profile B
  positiveA : ∀ p ∈ profile A, 0<p
  positiveB : ∀ p ∈ profile B, 0<p
  nonempty : 0<A.card
  ordered : A.card≤B.card
  labelsA : ∀ p, (group A p).sum=(group U p).sum
  labelsB : ∀ p, (group B p).sum=(group V p).sum
  productEq : G labels A*G labels B=G labels U*G labels V

def detects (A B U V : Side) (h : ℕ) : Prop :=
  0<h ∧ ∃ z p, change z A U h p≠0 ∨ change z B V h p≠0

structure ChangeOrder (A B U V : Side) (h : ℕ) : Prop where
  lower : 2≤h
  upper : h<A.card
  lowA : ∀ z, earlier z A U h
  lowB : ∀ z, earlier z B V h
  seen : ∃ z p, change z A U h p≠0 ∨ change z B V h p≠0

variable {A B U V : Side} {h : ℕ}

theorem DifferentData.cases (e : DifferentData A B U V) :
    (G labels A=G labels U ∧ G labels B=G labels V) ∨ ∃ h, ChangeOrder A B U V h := by
  classical
  by_cases equal : G labels A=G labels U
  · have hG := e.productEq
    rw [←equal] at hG
    exact Or.inl ⟨equal,mul_left_cancel₀ (G_nonzero e.nonempty) hG⟩
  have he : ∃ h, h<A.card ∧ detects A B U V h := by
    by_contra bad
    apply equal
    apply G_from_lower e.left
    intro z j hj lt p
    by_contra hn
    exact bad ⟨j,lt,hj,z,p,Or.inl hn⟩
  let i := Nat.find he
  obtain ⟨hi,pos,seen⟩ := Nat.find_spec he
  have first : 2 ≤ i := by
    by_contra! small
    have h₁ : Nat.find he=1 := by change Nat.find he<2 at small; omega
    obtain ⟨z,p,hp⟩ := seen
    rw [h₁] at hp
    exact hp.elim (fun hn => hn (first_from_labels z e.labelsA p))
      (fun hn => hn (first_from_labels z e.labelsB p))
  refine Or.inr ⟨i,first,hi,?_,?_,seen⟩
  · intro z j hj lt p
    by_contra hn
    exact (Nat.find_min he lt) ⟨lt.trans hi,hj,z,p,Or.inl hn⟩
  · intro z j hj lt p
    by_contra hn
    exact (Nat.find_min he lt) ⟨lt.trans hi,hj,z,p,Or.inr hn⟩

def Cross (L M : Multiset ℕ) (h : ℕ) (f g : ℕ → ℚ) : Prop :=
  (column L h f).divX * (base M).divX + (base L).divX * (column M h g).divX=0

theorem DifferentData.initial_cross (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) (z : ℕ → ℚ) :
    Cross (profile A) (profile B) h (entries z A U h) (entries z B V h) := by
  have hu := jet_before e.left (o.lowA z)
  have hv := jet_before e.right (o.lowB z)
  have he : trim z (input z A-input z U)*trim z (input z B) +
      trim z (input z U)*trim z (input z B-input z V)=0 := by
    rw [trim_sub,trim_sub]
    linear_combination trim_product z e.productEq
  have hc := congrArg (jet h) he
  have hp : 0<h := lt_of_lt_of_le (by decide : 0<2) o.lower
  rw [jet_add,mul_comm (trim z (input z A-input z U)),jet_start (trim_before z hu),
    jet_start (trim_before z hv),trim_base,trim_base,trim_first z hu,trim_first z hv,
    normalized_jet e.left hp (o.lowA z),normalized_jet e.right hp (o.lowB z),
    jet_zero,←e.left,mul_comm] at hc
  exact hc

end D7.RowRec
end
