import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap

/-!
# Two evaluation graphs

Lift compatible pairs of restrictions inside a rectangle. The common
top coefficient enforces the intersection at infinity. Work with pairs
in a quadratic algebra and read both signs on each graph.
-/

/-! Degree rectangles and their restrictions to a Frobenius graph. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q a b c d : ℕ} {P Q : K[X][Y]}

def Rect (P : K[X][Y]) (a b : ℕ) : Prop := xdeg P ≤ a ∧ P.natDegree ≤ b

lemma Rect.widen (hp : Rect P a b) (ha : a ≤ c) (hb : b ≤ d) : Rect P c d :=
  ⟨hp.1.trans ha,hp.2.trans hb⟩

lemma Rect.add (hp : Rect P a b) (hq : Rect Q a b) : Rect (P+Q) a b :=
  ⟨(xdeg_add_le P Q).trans (max_le hp.1 hq.1),
    (natDegree_add_le P Q).trans (max_le hp.2 hq.2)⟩

lemma Rect.sub (hp : Rect P a b) (hq : Rect Q a b) : Rect (P-Q) a b :=
  ⟨(xdeg_sub_le P Q).trans (max_le hp.1 hq.1),
    (natDegree_sub_le P Q).trans (max_le hp.2 hq.2)⟩

lemma Rect.mul (hp : Rect P a b) (hq : Rect Q c d) : Rect (P*Q) (a+c) (b+d) :=
  ⟨(xdeg_mul_le P Q).trans (Nat.add_le_add hp.1 hq.1),
    natDegree_mul_le.trans (Nat.add_le_add hp.2 hq.2)⟩

lemma Rect.flip (hp : Rect P a b) : Rect (swap P) b a := by
  exact ⟨by simpa only [xdeg,swap_swap_apply] using hp.2, hp.1⟩

lemma rect_C (f : K[X]) : Rect (C f) f.natDegree 0 :=
  ⟨(xdeg_C _).le, (natDegree_C _).le⟩

lemma rect_Y : Rect (Y : K[X][Y]) 0 1 := by
  simp only [Rect, xdeg, swap_Y, natDegree_C, natDegree_X, le_refl, and_self]

lemma Rect.power (hp : Rect P a b) (e : ℕ) : Rect (P^e) (e*a) (e*b) :=
  ⟨by rw [xdeg, map_pow]; exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp.1),
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp.2)⟩

lemma Rect.graph (hp : Rect P a b) (q : ℕ) :
    (collapse q P).natDegree ≤ a + q*b :=
  (collapse_degree q P).trans (Nat.add_le_add hp.1 (Nat.mul_le_mul_left q hp.2))

lemma Rect.top (hp : Rect P a b) (hq : 0 < q) :
    (collapse q P).coeff (a+q*b) = (P.coeff b).coeff a := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp.2), map_sum, finsetSum_coeff]
  rw [sum_eq_single_of_mem b (mem_range.mpr (Nat.lt_succ_self b))]
  · rw [map_mul, map_pow, collapse_C, collapse_X, ← pow_mul, coeff_mul_X_pow]
  intro i hi hne
  rw [map_mul, map_pow, collapse_C, collapse_X, ← pow_mul]
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_mul_le.trans_lt
  rw [natDegree_X_pow]
  have hil := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne
  exact Nat.add_lt_add_of_le_of_lt ((coeff_bound P i).trans hp.1)
    (Nat.mul_lt_mul_of_pos_left hil hq)

lemma Rect.share (hp : Rect P a b) (hq : 0 < q) :
    (collapse q P).coeff (a+q*b) = (collapse q (swap P)).coeff (b+q*a) := by
  rw [hp.top hq,hp.flip.top hq,coeff_swap]

lemma rect_sum {ι : Type*} (S : Finset ι) (B : ι → K[X][Y])
    (h : ∀ i ∈ S, Rect (B i) a b) : Rect (∑ i ∈ S, B i) a b := by
  refine ⟨?_,natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).2)⟩
  rw [xdeg,map_sum]
  exact natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).1)
end PaleyWeil

end

/-! One graph admits a direct lift by grouping consecutive powers. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q a b : ℕ} {P : K[X][Y]}

/-- The intervals beginning at the multiples of q cover the target. -/
lemma cover (hq : 1 ≤ q) (ha : q ≤ a+1) {n : ℕ} (hn : n ≤ a+q*b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ i + q*j = n := by
  by_cases h : q*b ≤ n
  · exact ⟨n-q*b,b,by omega,le_rfl,by omega⟩
  exact ⟨n % q,n/q,Nat.le_of_lt_succ ((Nat.mod_lt n hq).trans_le ha),
    (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm, ← not_le]) |>.le,
    Nat.mod_add_div n q⟩

lemma monomial_lift (hq : 1 ≤ q) (ha : q ≤ a+1) (c : K) (n : ℕ) (hn : n ≤ a+q*b) :
    ∃ P : K[X][Y], Rect P a b ∧ collapse q P = C c * X^n := by
  obtain ⟨i,j,hi,hj,rfl⟩ := cover hq ha hn
  refine ⟨C (C c * X^i) * Y^j, ?_, ?_⟩
  · have ht : (C c * X^i).natDegree ≤ i := by
      simpa only [natDegree_C, natDegree_X_pow, zero_add] using
        (natDegree_mul_le (p := C c) (q := X^i))
    exact ((rect_C _).mul (rect_Y.power j)).widen (by simpa using ht.trans hi) (by simpa)
  rw [map_mul,collapse_C,map_pow,collapse_X,← pow_mul,pow_add,mul_assoc]

theorem graph_lift (hq : 1 ≤ q) (ha : q ≤ a+1) {f : K[X]}
    (hf : f.natDegree ≤ a+q*b) :
    ∃ P : K[X][Y], Rect P a b ∧ collapse q P = f := by
  classical
  have hex (i : ℕ) (hi : i ∈ range (f.natDegree+1)) :=
    monomial_lift hq ha (f.coeff i) i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hf)
  choose! G hG hg using hex
  refine ⟨∑ i ∈ range (f.natDegree+1), G i, rect_sum _ _ hG, ?_⟩
  rw [map_sum]
  exact (sum_congr rfl hg).trans (f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)).symm

lemma eval_flip (P : K[X][Y]) (x y : K) :
    (swap P).evalEval x y = P.evalEval y x := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add,evalEval_add,evalEval_add,hp,hr]
  | monomial n f =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, swap_C, swap_Y,
        evalEval_mul,evalEval_mul,evalEval_map_C,evalEval_C,evalEval_pow,evalEval_pow,
        evalEval_X,evalEval_C,eval_X]

lemma graph_share (P : K[X][Y]) {x : K} (hx : (x^q)^q = x) :
    (collapse q P).eval x = (collapse q (swap P)).eval (x^q) := by
  rw [collapse_eval,collapse_eval,hx,eval_flip]
end PaleyWeil

end

/-! The equations of the two graphs and their common rational points. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q a b : ℕ} {P : K[X][Y]}

def branch (S : Finset K) : K[X] := ∏ x ∈ S, (X - C x)

lemma branch_dvd {f : K[X]} {S : Finset K} (h : ∀ x ∈ S, f.eval x = 0) :
    branch S ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hf S.val).mpr
  exact val_le_iff_val_subset.mpr fun x hx => (mem_roots hf).mpr (h x hx)

lemma branch_univ [Fintype K] {n : ℕ} (hn : Fintype.card K = n) :
    branch (univ : Finset K) = X^n - X := by
  subst n
  have hs : (X^Fintype.card K-X : K[X]).Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,card_val,card_univ,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
  have hm : (X^Fintype.card K-X : K[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast (Fintype.one_lt_card (α := K))
  rw [hs.eq_prod_roots_of_monic hm,FiniteField.roots_X_pow_card_sub_X]
  rfl

def axis (K : Type*) [Field K] (q : ℕ) : K[X][Y] := Y - C (X^q)
def cross (K : Type*) [Field K] (q : ℕ) : K[X][Y] :=
  axis K q * (-swap (axis K q))

lemma rect_axis : Rect (axis K q) q 1 := by
  refine (rect_Y.widen (Nat.zero_le q) le_rfl).sub ?_
  exact (rect_C _).widen (by rw [natDegree_X_pow]) (by omega)

lemma axis_dvd : axis K q ∣ P ↔ collapse q P = 0 := dvd_iff_isRoot

lemma axis_other (q : ℕ) :
    collapse q (swap (axis K q)) = X-X^(q*q) := by
  rw [axis,map_sub,swap_Y,C_pow, map_pow, swap_X,
    map_sub,collapse_C,map_pow,collapse_X,← pow_mul]

lemma axis_other_ne (hq : 1 < q) : collapse q (swap (axis K q)) ≠ 0 := by
  rw [axis_other,sub_ne_zero]
  exact (sub_ne_zero.mp (X_pow_sub_X_ne_zero (R := K) (one_lt_mul_of_lt_of_le hq hq.le))).symm

lemma cross_ne (K : Type*) [Field K] (q : ℕ) : cross K q ≠ 0 := by
  have h : axis K q ≠ 0 := X_sub_C_ne_zero _
  exact mul_ne_zero h (neg_ne_zero.mpr ((map_ne_zero_iff _ swap.injective).mpr h))

lemma graph_zero (K : Type*) [Field K] (q : ℕ) :
    collapse q (cross K q) = 0 ∧ collapse q (swap (cross K q)) = 0 := by
  have h : collapse q (axis K q) = 0 := axis_dvd.mp dvd_rfl
  simp only [cross, map_mul, map_neg, swap_swap_apply, h, neg_zero, zero_mul, mul_zero,
    and_self]

lemma swapped_dvd {P R : K[X][Y]} (hp : P ∣ swap R) :
    swap P ∣ R := by
  obtain ⟨Z,hz⟩ := hp
  use swap Z
  rw [← map_mul,← hz,swap_swap_apply]

lemma cancel_axis (hq : 1 < q) (R : K[X][Y])
    (hz : collapse q (swap (axis K q * R)) = 0) : -swap (axis K q) ∣ R := by
  rw [map_mul,map_mul] at hz
  have hR : collapse q (swap R) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (axis_other_ne (K := K) hq)
  obtain ⟨s,hs⟩ := swapped_dvd (axis_dvd.mpr hR)
  exact ⟨-s, hs.trans (by ring)⟩

lemma cross_of_zero (hq : 1 < q) (h : collapse q P = 0)
    (h' : collapse q (swap P) = 0) : cross K q ∣ P := by
  obtain ⟨R,hR⟩ := axis_dvd.mpr h
  rw [hR] at h' ⊢
  exact mul_dvd_mul_left (axis K q) (cancel_axis hq R h')

lemma cross_degree (K : Type*) [Field K] {q : ℕ} (hh : 0 < q) :
    (cross K q).natDegree = q+1 ∧ xdeg (cross K q) = q+1 := by
  have h : axis K q ≠ 0 := X_sub_C_ne_zero _
  have hr : (axis K q).natDegree = 1 := natDegree_X_sub_C _
  have hq : (swap (axis K q)).natDegree = q := by
    rw [axis,map_sub,swap_Y,C_pow,map_pow,swap_X,natDegree_sub_eq_right_of_natDegree_lt,
      natDegree_X_pow]
    rw [natDegree_C,natDegree_X_pow]
    omega
  have h' := (map_ne_zero_iff _ swap.injective).mpr h
  rw [cross,xdeg,map_mul,map_neg,swap_swap_apply,natDegree_mul h (neg_ne_zero.mpr h'),
      natDegree_mul h' (neg_ne_zero.mpr h),natDegree_neg,natDegree_neg,hr,hq,add_comm 1]
  exact ⟨rfl,rfl⟩
end PaleyWeil

end

/-! Simultaneous interpolation on the two graphs with prescribed corner. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q a b : ℕ} {P : K[X][Y]}

lemma top_zero {p : K[X]} {n : ℕ} (hp : p ≠ 0) (hle : p.natDegree ≤ n)
    (ht : p.coeff n = 0) : p.natDegree < n :=
  lt_of_le_of_ne hle fun h => by
    rw [← h, coeff_natDegree, leadingCoeff_eq_zero] at ht
    exact hp ht

lemma gap_bound (hq : 1 < q) (hb : q ≤ b) {R : K[X]}
    (hle : ((X^(q*q)-X)*R).natDegree ≤ b+q*a)
    (hz : ((X^(q*q)-X)*R).coeff (b+q*a) = 0) :
    R.natDegree ≤ b-1+q*(a-q) := by
  by_cases h : R = 0
  · simp [h]
  have hg : 1 < q*q := one_lt_mul_of_lt_of_le hq hq.le
  have ht := top_zero (mul_ne_zero (X_pow_sub_X_ne_zero (R := K) hg) h) hle hz
  rw [natDegree_mul (X_pow_sub_X_ne_zero hg) h,natDegree_X_pow_sub_X hg] at ht
  rw [Nat.mul_sub]
  omega

lemma two_graphs [Fintype K] (hc : Fintype.card K = q*q)
    (hq : 1 < q) (ha : q ≤ a) (hb : q ≤ b)
    {f g : K[X]} (hf : f.natDegree ≤ a+q*b) (hg : g.natDegree ≤ b+q*a)
    (hv : ∀ x : K, f.eval x = g.eval (x^q))
    (ht : f.coeff (a+q*b) = g.coeff (b+q*a)) :
    ∃ P : K[X][Y], Rect P a b ∧ collapse q P = f ∧ collapse q (swap P) = g := by
  obtain ⟨P,hP,rfl⟩ := graph_lift hq.le (ha.trans (Nat.le_succ _)) hf
  have hr (x : K) : (x^q)^q=x := by
    rw [← pow_mul,← hc,FiniteField.pow_card]
  have hd : X^(q*q)-X ∣ g - collapse q (swap P) := by
    rw [← branch_univ hc]
    apply branch_dvd
    intro x _
    have h := hv (x^q)
    rw [hr] at h
    rw [eval_sub,← h,graph_share P (hr (x^q)),hr,sub_self]
  obtain ⟨R,hR⟩ := hd
  have hh : R.natDegree ≤ b-1+q*(a-q) := by
    apply gap_bound hq hb
    · rw [← hR]
      exact (natDegree_sub_le _ _).trans (max_le hg (hP.flip.graph q))
    rw [← hR,coeff_sub,← ht,hP.share (by omega : 0 < q),sub_self]
  obtain ⟨Z,hZ,rfl⟩ := graph_lift hq.le (show q ≤ b-1+1 by omega) hh
  refine ⟨P-axis K q*swap Z,hP.sub ?_,?_,?_⟩
  · exact (rect_axis.mul hZ.flip).widen (by omega) (by omega)
  · rw [map_sub,map_mul,show collapse q (axis K q) = 0 from axis_dvd.mp dvd_rfl,
         zero_mul,sub_zero]
  rw [map_sub,map_mul,swap_swap_apply,map_sub,map_mul,axis_other]
  linear_combination -hR
end PaleyWeil

end

/-! Quadratic pairs, evaluation on either sheet and scalar cancellation. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate QuadraticAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {u f : R}

abbrev Rad (u : R) := QuadraticAlgebra R u 0

abbrev put (u : R) : R →+* Rad u := algebraMap R (Rad u)

lemma put_dvd {z : Rad u} : put u f ∣ z ↔ f ∣ z.re ∧ f ∣ z.im :=
  algebraMap_dvd_iff

lemma put_re (f : R) (z : Rad u) : (put u f * z).re = f*z.re := by
  simp [put]

lemma put_im (f : R) (z : Rad u) : (put u f * z).im = f*z.im := by
  simp [put]

lemma put_cancel [IsDomain R] (hf : f ≠ 0) {a b : Rad u}
    (he : put u f * a = put u f * b) : a=b := by
  apply QuadraticAlgebra.ext
  · have h := congrArg QuadraticAlgebra.re he
    rw [put_re,put_re] at h
    exact mul_left_cancel₀ hf h
  have h := congrArg QuadraticAlgebra.im he
  rw [put_im,put_im] at h
  exact mul_left_cancel₀ hf h

lemma norm_pair (z : Rad u) : z.norm = z.re^2-u*z.im^2 := by
  rw [norm_def]
  ring

lemma star_pair (z : Rad u) : (star z).re = z.re := by simp

def atRoot (ρ : R →+* S) (w : S) (hw : w^2=ρ u) : Rad u →+* S where
  toFun H := ρ H.re + w*ρ H.im
  map_one' := by simp
  map_zero' := by simp
  map_add' H T := by simp only [re_add,im_add,map_add]; ring
  map_mul' H T := by
    simp only [re_mul,im_mul,map_add,map_mul,map_zero,← hw]
    ring

lemma atRoot_def {ρ : R →+* S} {w : S} (hw : w^2=ρ u) (z : Rad u) :
    atRoot ρ w hw z = ρ z.re + w * ρ z.im := rfl

lemma atRoot_star {ρ : R →+* S} {w : S} (hw : w^2=ρ u) (z : Rad u) :
    atRoot ρ w hw (star z) = ρ z.re - w * ρ z.im := by
  rw [atRoot_def,star_pair,im_star,map_neg,mul_neg,sub_eq_add_neg]

lemma sheets_zero [IsDomain S] {ρ : R →+* S} {w : S} {hw : w^2=ρ u}
    {z : Rad u} (ht : (2:S) ≠ 0) (hn : w ≠ 0)
    (ha : atRoot ρ w hw z = 0) (hb : atRoot ρ w hw (star z) = 0) :
    ρ z.re = 0 ∧ ρ z.im = 0 := by
  rw [atRoot_def] at ha
  rw [atRoot_star] at hb
  constructor
  · apply (mul_eq_zero.mp _).resolve_left ht
    linear_combination ha + hb
  apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero ht hn)
  linear_combination ha - hb

lemma eval_put {ρ : R →+* S} {w : S} (hw : w^2=ρ u) (f : R) :
    atRoot ρ w hw (put u f) = ρ f := by simp [atRoot_def,put]

lemma eval_star_put {ρ : R →+* S} {w : S} (hw : w^2=ρ u) (f : R) :
    atRoot ρ w hw (star (put u f)) = ρ f := by rw [atRoot_star]; simp [put]
end PaleyWeil

end

/-! A quadratic cover split along two prescribed graphs. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a b j : ℕ}

/-- Read a bivariate polynomial from the first or second graph. -/
def orient (i : Bool) : K[X][Y] ≃ₐ[K] K[X][Y] :=
  if i then swap else AlgEquiv.refl

lemma turn_twice (i : Bool) (P : K[X][Y]) : orient i (orient i P) = P := by
  cases i
  · rfl
  exact swap_swap_apply _

lemma turn_cross (i : Bool) : orient i (cross K q) = cross K q := by
  cases i
  · rfl
  change swap (cross K q) = _
  rw [cross,map_mul,map_neg,swap_swap_apply]
  ring

def readAt (q : ℕ) (i : Bool) : K[X][Y] →+* K[X] :=
  (collapse q).comp (orient i).toRingHom

lemma read_first (q : ℕ) (P : K[X][Y]) : readAt q false P = collapse q P := rfl
lemma read_last (q : ℕ) (P : K[X][Y]) : readAt q true P = collapse q (swap P) := rfl

lemma read_box {a : ℕ} {P : K[X][Y]} (h : P ∈ box K a) (q : ℕ) (i : Bool) :
    (readAt q i P).natDegree ≤ (q+1)*a := by
  have hp : Rect P a a := h
  rw [add_mul,one_mul,add_comm]
  cases i
  · exact hp.graph q
  exact hp.flip.graph q

lemma read_smul (q : ℕ) (i : Bool) (x : K) (P : K[X][Y]) :
    readAt q i (x • P) = x • readAt q i P := by
  change collapse q (orient i (x • P)) = x • collapse q (orient i P)
  rw [map_smul,collapse_smul]

/-- Square-root data on a pair of Frobenius graphs. -/
structure Deck (K : Type*) [Field K] (q k : ℕ) where
  big : 1 < q
  two : (2:K[X]) ≠ 0
  U : K[X][Y]
  ht : U ∈ box K (k+k)
  root : Bool → K[X]
  nz : ∀ i, root i ≠ 0
  eq : ∀ i, (root i)^2 = readAt q i U
  deg : ∀ i, (root i).natDegree ≤ (q+1)*k

namespace Deck

variable (A : Deck K q k)

def probe (i : Bool) : Rad A.U →+* K[X] :=
  atRoot (readAt q i) (A.root i) (A.eq i)

lemma probe_def (i : Bool) (H : Rad A.U) :
    A.probe i H = readAt q i H.re + A.root i * readAt q i H.im := rfl

lemma probe_smul (i : Bool) (x : K) (H : Rad A.U) :
    A.probe i (x • H) = x • A.probe i H := by
  rw [probe_def,probe_def,QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,
    read_smul,read_smul,mul_smul_comm,smul_add]

lemma probe_both (i : Bool) (H : Rad A.U)
    (ha : A.probe i H = 0) (hb : A.probe i (star H) = 0) :
    readAt q i H.re = 0 ∧ readAt q i H.im = 0 :=
  sheets_zero A.two (A.nz i) (hw := A.eq i) ha hb

lemma detect {H : Rad A.U}
    (h : ∀ i, A.probe i H = 0 ∧ A.probe i (star H) = 0) :
    put A.U (cross K q) ∣ H := by
  have z (i : Bool) := A.probe_both i H (h i).1 (h i).2
  exact put_dvd.mpr ⟨cross_of_zero A.big (z false).1 (z true).1,
    cross_of_zero A.big (z false).2 (z true).2⟩

end Deck
end PaleyWeil

end
