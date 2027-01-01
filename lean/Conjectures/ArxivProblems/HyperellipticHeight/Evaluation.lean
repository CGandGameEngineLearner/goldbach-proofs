import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Tests
import Conjectures.ArxivProblems.HyperellipticHeight.Dimensions
import Conjectures.ArxivProblems.HyperellipticHeight.Directions

/-!
# Apply the count to a squarefree input

Separate rational zeros, negative values and the missing roots.
The correction at infinity depends on parity and the leading term.
The resulting cost is sharp at the claimed extreme.
-/

/-! Fixed boxes contain both the common factor and the remaining error. The error cancels on a subsequence. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a c d j l h r t x : ℕ}

lemma divisor_box {P Q : K[X][Y]} (hp : P ≠ 0) (hq : P ∈ box K a)
    (hd : Q ∣ P) : Q ∈ box K a := by
  have hb := mem_box.mp hq
  apply mem_box.mpr
  exact ⟨(natDegree_le_of_dvd (map_dvd swap hd)
    ((map_ne_zero_iff _ swap.injective).mpr hp)).trans hb.1,
      (natDegree_le_of_dvd hd hp).trans hb.2⟩

namespace Deck

variable {A : Deck K q k} {H T : Rad A.U}

lemma Level.strip (ha : A.Level j H) (ht : A.Test T) (hn : H ≠ 0)
    (hf : A.Fits (j*d+c) H) (hd : q+1=2*d) (hz : H.norm ≠ 0) :
    ∃ w : box K (c+c) × box K (c+c), ∃ V : Rad A.U, PrimitivePair V ∧
      V.norm ≠ 0 ∧ w.1.val ≠ 0 ∧ w.1.val * V.norm = cross K q ^ j * w.2.val := by
  obtain ⟨g,V,hv,he⟩ := primitive_part hn
  have hh : put A.U (g*V.norm) = H*star V := by
    rw [map_mul,he,mul_assoc]
    exact congrArg (put A.U g * ·) (QuadraticAlgebra.algebraMap_norm_eq_mul_star V)
  obtain ⟨s,hs⟩ := ha.restrict ht hh
  have ht' : H.norm = cross K q ^ j * (g*s) := by
    rw [he,norm_put_mul,hs,mul_left_comm]
  have hb := hf.norm
  rw [ht'] at hb hz
  have hns := (mul_ne_zero_iff.mp hz).2
  have hc : g*s ∈ box K (c+c) := by
    have hm := remove_box (lt_trans Nat.zero_lt_one A.big) hb
    rw [hd,show j*d+c+(j*d+c)-j*(2*d) = c+c by
      rw [← mul_assoc,mul_comm j 2,mul_assoc,two_mul];omega] at hm
    exact hm
  have hn' : V.norm ≠ 0 := by
    intro hv'
    rw [hv',mul_zero] at hs
    exact hz (by rw [mul_left_comm,← hs,mul_zero])
  exact ⟨⟨⟨_,divisor_box hns hc (dvd_mul_right _ _)⟩,⟨_,divisor_box hns hc
    (dvd_mul_left _ _)⟩⟩,V,hv,hn',(mul_ne_zero_iff.mp hns).1,hs⟩

lemma two_unit (A : Deck K q k) : IsUnit (2:K[X][Y]) := by
  have h : (2:K) ≠ 0 := by
    intro he
    apply A.two
    simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) he
  simpa only [map_ofNat] using (((isUnit_iff_ne_zero.mpr h).map (C : K →+* K[X])).map
    (C : K[X] →+* K[X][Y]))

lemma Data.pure [Finite K] (D : A.Data l h r t) (z : Balance q k l h r t d x)
    (hu : Squarefree A.U) (hm : ¬ IsUnit A.U) :
    ∃ v : ℕ, 0 < v ∧ ∃ W : Rad A.U, PrimitivePair W ∧ W.norm = cross K q ^ v := by
  let c := t+h+k
  let I := ↥(box K (c+c))
  have : Finite I := Finite.of_injective (getCoeffs (K := K) (c+c)) (getCoeffs_injective _)
  refine from_finite (fun w : I × I => w.1.val) (fun w => w.2.val) ?_ hu A.two_unit
  intro n
  obtain ⟨H,hn,hf,hl⟩ := D.plenty z n (le_refl c)
  exact hl.strip (D.sample false).tv hn hf z.half (norm_nonzero hu hm H hn)

end Deck
end PaleyWeil

end

/-! At nonnegative excess the polynomial argument supplies an exact primitive norm. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

namespace Deck

variable {A : Deck K q k} {i : Bool} {S : A.Side i h b u}

variable {x : ℕ}

lemma Census.balance (H : A.Census h b u x) (w : Window q k l h r b u) (hd : q+1=2*d) :
    Balance q k l h r (H.common.card+1-u) d x := by
  have hu := H.cap
  have hw := w.width
  have hr := w.room
  rw [Nat.mul_sub] at hw
  have hk := Nat.mul_le_mul_left (q+1) (show k ≤ l by omega)
  have he : b+r+u+(q+1)*k=(q+1)*l := by omega
  have hh : H.common.card+1-u+u = H.common.card+1 := by omega
  refine ⟨hd,w.large,?_,?_⟩
  · linarith only [H.excess,he]
  linarith only [H.excess,H.size,hh]

lemma Census.conclusion [Fintype K] (H : A.Census h b u x)
    (hc : Fintype.card K=q*q) (hd : q+1=2*d)
    (hu : Squarefree A.U) (hm : ¬ IsUnit A.U) :
    x=0 ∧ ∃ v : ℕ, 0 < v ∧ ∃ W : Rad A.U, PrimitivePair W ∧ W.norm = cross K q ^ v := by
  obtain ⟨l,r,w⟩ := Window.obtain_large q k h b u
  obtain ⟨D⟩ := H.data hc w
  have z := H.balance w hd
  exact ⟨D.no_excess z (norm_nonzero hu hm),D.pure z hu hm⟩

end Deck
end PaleyWeil

end

/-! A product of vertical and horizontal branch factors is squarefree. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {F G : K[X]}

def grid (F G : K[X]) : K[X][Y] := C F * swap (C G)

lemma swap_grid (F G : K[X]) : swap (grid F G) = grid G F := by
  rw [grid,grid,map_mul,swap_swap_apply,mul_comm]

lemma grid_bound (F G : K[X]) : Rect (grid F G) F.natDegree G.natDegree :=
  ((rect_C F).mul (rect_C G).flip).widen (by omega) (by omega)

lemma factor_C {D : K[X][Y]} (hf : F ≠ 0) (hd : D ∣ C F) : D = C (D.coeff 0) := by
  have h := natDegree_le_of_dvd hd (C_ne_zero.mpr hf)
  rw [natDegree_C] at h
  exact eq_C_of_natDegree_eq_zero (by omega)

lemma squarefree_C (hf : Squarefree F) : Squarefree (C F) := by
  intro D hd
  have he := factor_C hf.ne_zero ((dvd_mul_right _ _).trans hd)
  rw [he,← map_mul] at hd
  have hv := map_dvd (evalRingHom (0:K[X])) hd
  simp only [coe_evalRingHom,eval_C] at hv
  rw [he]
  exact (hf _ hv).map _

lemma squarefree_swap {P : K[X][Y]} (hp : Squarefree P) : Squarefree (swap P) := by
  intro D hd
  have he := swapped_dvd hd
  rw [map_mul] at he
  have ht := (hp _ he).map swap
  rwa [swap_swap_apply] at ht

lemma grid_rel (hf : F ≠ 0) (hg : G ≠ 0) : IsRelPrime (C F) (swap (C G)) := by
  intro D ha hb
  have hn : D ≠ 0 := ne_zero_of_dvd_ne_zero (C_ne_zero.mpr hf) ha
  have he := factor_C hf ha
  have h : (swap D).natDegree ≤ 0 := (natDegree_le_of_dvd (swapped_dvd hb)
    (C_ne_zero.mpr hg)).trans (by rw [natDegree_C])
  set f := D.coeff 0
  have hz : f ≠ 0 := by intro hx; rw [he,hx,map_zero] at hn;contradiction
  rw [he,swap_C,natDegree_map_eq_of_injective C_injective] at h
  have ht := eq_C_of_natDegree_eq_zero (show f.natDegree=0 by omega)
  have hu : f.coeff 0 ≠ 0 := fun hy => hz (ht.trans (by rw [hy,map_zero]))
  rw [he,ht]
  exact ((isUnit_iff_ne_zero.mpr hu).map C).map C

lemma grid_free (hf : Squarefree F) (hg : Squarefree G) : Squarefree (grid F G) :=
  squarefree_mul_iff.mpr ⟨grid_rel hf.ne_zero hg.ne_zero,squarefree_C hf,
    squarefree_swap (squarefree_C hg)⟩

lemma grid_large (hf : 0 < F.natDegree) (G : K[X]) : ¬ IsUnit (grid F G) := by
  intro h
  have hu := (isUnit_of_dvd_unit (dvd_mul_right _ _) h).map (evalRingHom (0 : K[X]))
  simp only [coe_evalRingHom,eval_C] at hu
  exact hf.ne' (natDegree_eq_zero_of_isUnit hu)
end PaleyWeil

end

/-! The half-order conjugation and its action on polynomials. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] {q d k a b h u x δ : ℕ} {F G : K[X]}

structure SquareField (K : Type*) [Field K] [Fintype K] (q d : ℕ) where
  card : Fintype.card K = q*q
  odd : ringChar K ≠ 2
  big : 1 < q
  half : q+1=2*d
  σ : K →+* K
  act : ∀ x, σ x = x^q
  expand : ∀ F : K[X], (F.map σ).comp (X^q) = F^q

def squareField {p n : ℕ} [Fact p.Prime] [CharP K p]
    (hc : Fintype.card K=q*q) (ho : ringChar K ≠ 2)
    (hb : 1 < q) (hd : q+1=2*d) (he : q=p^n) : SquareField K q d where
  card := hc
  odd := ho
  big := hb
  half := hd
  σ := iterateFrobenius K p n
  act x := by rw [he];rfl
  expand F := by
    rw [he,← expand_eq_comp_X_pow,← map_expand, map_iterateFrobenius_expand]

namespace SquareField

variable (L : SquareField K q d)

include L in
lemma twice (x : K) : (x^q)^q=x := by
  rw [← pow_mul,← L.card,FiniteField.pow_card]

include L in
lemma two : (2:K[X]) ≠ 0 := by
  have h := C_ne_zero.mpr (Ring.two_ne_zero L.odd)
  rwa [map_ofNat] at h

include L in
lemma pos : 0 < d := by have := L.half;omega

def bar (F : K[X]) : K[X] := F.map L.σ

lemma bar_bar (F : K[X]) : L.bar (L.bar F) = F := by
  have he : L.σ.comp L.σ = RingHom.id K := by
    ext x
    rw [RingHom.comp_apply,L.act,L.act,L.twice,RingHom.id_apply]
  rw [bar,bar,Polynomial.map_map,he,Polynomial.map_id]

lemma bar_degree (F : K[X]) : (L.bar F).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective L.σ.injective F

lemma bar_leading (F : K[X]) : (L.bar F).leadingCoeff = F.leadingCoeff^q := by
  rw [bar,leadingCoeff_map_of_injective L.σ.injective,L.act]

lemma bar_eval (F : K[X]) (x : K) : (L.bar F).eval (x^q) = (F.eval x)^q := by
  rw [bar,← L.act,eval_map_apply,L.act]

lemma bar_free (hf : Squarefree F) : Squarefree (L.bar F) := by
  intro P hd
  obtain ⟨V,hv⟩ := hd
  have he : F = L.bar P*L.bar P*L.bar V := by
    calc
      F = L.bar (L.bar F) := (L.bar_bar F).symm
      _ = _ := by rw [hv];simp only [bar,Polynomial.map_mul]
  have ht := (hf (L.bar P) ⟨_,he⟩).map (mapRingHom L.σ)
  change IsUnit (L.bar (L.bar P)) at ht
  rwa [L.bar_bar] at ht

include L in
lemma fixed {x : K} (hx : IsSquare x) : x^d = (x^q)^d := by
  obtain ⟨a,rfl⟩ := hx
  rw [show ((a*a)^q)^d = ((a*a)^d)^q by rw [← pow_mul,← pow_mul,mul_comm q d],
    ← sq,← pow_mul,← L.half,pow_succ,mul_pow,L.twice,mul_comm]

end SquareField
end PaleyWeil

end

/-! The deck attached to a polynomial of either parity. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] {q d k a b h u x δ : ℕ} {F G : K[X]}

/-- A squarefree polynomial of degree 2k or 2k-1. The parity records
the possible branch at infinity. -/
structure Shape (F : K[X]) (k δ : ℕ) : Prop where
  free : Squarefree F
  pos : 1 ≤ k
  cap : δ ≤ 1
  degree : F.natDegree+δ=k+k

omit [Fintype K] in
lemma Shape.lower (H : Shape F k δ) : 0 < F.natDegree := by
  have := H.pos; have := H.cap; have := H.degree;omega

omit [Fintype K] in
lemma Shape.bound (H : Shape F k δ) : F.natDegree ≤ k+k := by have := H.degree;omega

namespace SquareField

variable (L : SquareField K q d)

def side (F : K[X]) (i : Bool) : K[X] := if i then L.bar F else F

lemma side_bar (F : K[X]) (i : Bool) : L.bar (L.side F i) = L.side F (!i) := by
  cases i
  · rfl
  exact L.bar_bar F

lemma side_shape (H : Shape F k δ) (i : Bool) : Shape (L.side F i) k δ := by
  cases i
  · exact H
  exact ⟨L.bar_free H.free,H.pos,H.cap,by
    change (L.bar F).natDegree+δ=_
    rw [L.bar_degree,H.degree]⟩

lemma grid_flip (F : K[X]) (i : Bool) :
    orient i (grid (L.side F i) (L.side F (!i))) = grid F (L.bar F) := by
  cases i
  · rfl
  exact swap_grid (L.bar F) F

lemma read_grid (F : K[X]) (i : Bool) :
    readAt q i (grid F (L.bar F)) = (L.side F i)^(q+1) := by
  rw [← L.grid_flip F i,turn_read,grid,map_mul,collapse_C,reverse_C,← L.side_bar]
  rw [bar,L.expand,pow_succ']

def deck (H : Shape F k δ) : Deck K q k where
  big := L.big
  two := L.two
  U := grid F (L.bar F)
  ht := (grid_bound _ _).widen H.bound (by rw [L.bar_degree];exact H.bound)
  root i := (L.side F i)^d
  nz i := pow_ne_zero _ (L.side_shape H i).free.ne_zero
  eq i := by rw [← pow_mul,mul_comm d,← L.half,L.read_grid]
  deg i := by
    rw [natDegree_pow,L.half,show 2*d*k=d*(k+k) by ring]
    exact Nat.mul_le_mul_left _ (L.side_shape H i).bound

lemma deck_div (H : Shape F k δ) (i : Bool) {J : K[X]} (hd : J ∣ L.side F i) :
    orient i (C J) ∣ (L.deck H).U := by
  rw [show (L.deck H).U = _ from (L.grid_flip F i).symm]
  apply Deck.turn_dvd
  unfold grid
  apply dvd_mul_of_dvd_left
  obtain ⟨j, hj⟩ := hd
  exact ⟨C j, by rw [hj, map_mul]⟩

end SquareField
end PaleyWeil

end

/-! Rational zeros, nonsquare fibers and the remaining monic factor. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

def zerosOf (F : K[X]) := univ.filter fun x : K => F.eval x = 0

def dark (F : K[X]) := univ.filter fun x : K => quadraticChar K (F.eval x) = -1

def flag (F : K[X]) (δ : ℕ) : ℕ :=
  if δ=0 ∧ quadraticChar K F.leadingCoeff = -1 then 1 else 0

lemma flag_cap (F : K[X]) (δ : ℕ) : flag F δ ≤ 1 := by unfold flag;split <;> omega

lemma zeros_iff (F : K[X]) (x : K) : x ∈ zerosOf F ↔ F.eval x=0 := by simp [zerosOf]

lemma dark_iff (F : K[X]) (x : K) : x ∈ dark F ↔ ¬ IsSquare (F.eval x) := by
  simp only [dark,mem_filter,mem_univ,true_and,quadraticChar_neg_one_iff_not_isSquare]

lemma remote (hf : Squarefree F) :
    ∃ J : K[X], J.Monic ∧ (∀ x, J.eval x ≠ 0) ∧ J ∣ F ∧
      (zerosOf F).card+J.natDegree=F.natDegree := by
  have hd : branch (zerosOf F) ∣ F := branch_dvd fun x => (zeros_iff F x).mp
  obtain ⟨P,hp⟩ := hd
  have hne := hf.ne_zero
  rw [hp] at hne
  have hn := (mul_ne_zero_iff.mp hne).2
  have hc := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
  have rel : IsRelPrime (branch (zerosOf F)) P := IsRelPrime.of_squarefree_mul (by rw [← hp]; exact hf)
  refine ⟨P*C P.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv hn,?_,?_,?_⟩
  · intro x hx
    rw [eval_mul,eval_C] at hx
    have hP := (mul_eq_zero.mp hx).resolve_right hc
    have hr := dvd_iff_isRoot.mpr (show P.IsRoot x from hP)
    have hxF : x ∈ zerosOf F := (zeros_iff _ _).mpr (by rw [hp,eval_mul,hP,mul_zero])
    exact not_isUnit_X_sub_C x (rel (dvd_iff_isRoot.mpr ((branch_eval _ _).mpr hxF)) hr)
  · rw [hp]
    rw [mul_comm (branch _)]
    exact mul_dvd_mul_left _ ((isUnit_iff_ne_zero.mpr hc).map C).dvd
  · have he := congrArg natDegree hp
    rw [natDegree_mul (branch_monic _).ne_zero hn,branch_deg] at he
    rw [natDegree_mul hn (C_ne_zero.mpr hc),natDegree_C,add_zero,he]
end PaleyWeil

end

/-! Conjugating the dark fibers, rational zeros and remote divisor. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

namespace SquareField

variable (L : SquareField K q d)

omit [DecidableEq K] in
include L in
lemma square_iff (x : K) : IsSquare (x^q) ↔ IsSquare x := by
  constructor
  · intro h
    have hs := h.pow q
    rwa [L.twice] at hs
  exact fun h => h.pow q

omit [DecidableEq K] in
include L in
lemma conj_card (S T : Finset K) (hh : ∀ x, x ∈ S ↔ x^q ∈ T) : S.card = T.card := by
  refine card_bij' (fun x _ => x^q) (fun y _ => y^q) ?_ ?_ ?_ ?_
  · exact fun x => (hh x).mp
  · intro y hy
    rwa [hh,L.twice]
  · exact fun x _ => L.twice x
  exact fun y _ => L.twice y

lemma side_zeros (F : K[X]) (i : Bool) :
    (zerosOf (L.side F i)).card = (zerosOf F).card := by
  cases i
  · rfl
  change (zerosOf (L.bar F)).card = _
  symm
  apply L.conj_card
  intro x
  rw [zeros_iff,zeros_iff,L.bar_eval,pow_eq_zero_iff (by have := L.big;omega)]

lemma side_dark (F : K[X]) (i : Bool) :
    (dark (L.side F i)).card = (dark F).card := by
  cases i
  · rfl
  change (dark (L.bar F)).card = _
  symm
  apply L.conj_card
  intro x
  rw [dark_iff,dark_iff,L.bar_eval,L.square_iff]

lemma side_lead (hf : flag F 0=0) (i : Bool) :
    IsSquare (L.side F i).leadingCoeff := by
  have hz : IsSquare F.leadingCoeff := by
    by_contra hn
    rw [flag,ite_eq_left ⟨rfl,quadraticChar_neg_one_iff_not_isSquare.mpr hn⟩] at hf
    contradiction
  cases i
  · exact hz
  change IsSquare (L.bar F).leadingCoeff
  rwa [L.bar_leading,L.square_iff]

lemma remote_side (H : Shape F k δ) (i : Bool) :
    ∃ J : K[X], J.Monic ∧ (∀ x, J.eval x ≠ 0) ∧ J ∣ L.side F i ∧
      J.natDegree = F.natDegree - (zerosOf F).card := by
  obtain ⟨J,hj,hn,hd,he⟩ := remote (L.side_shape H i).free
  rw [L.side_zeros] at he
  have hh := (L.side_shape H i).degree
  have hf := H.degree
  exact ⟨J,hj,hn,hd,by omega⟩

end SquareField
end PaleyWeil

end

/-! The character sum includes the fiber at infinity. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

def total (F : K[X]) (δ : ℕ) : ℤ :=
  ∑ x : K, quadraticChar K (F.eval x) + if δ=0 then quadraticChar K F.leadingCoeff else 0

lemma single_count (y : K) :
    quadraticChar K y = 1 - (if y=0 then 1 else 0) -
      2*(if quadraticChar K y = -1 then 1 else 0) := by
  by_cases hy : y=0
  · rw [hy,quadraticChar_zero,ite_eq_left rfl];decide
  rcases quadraticChar_dichotomy hy with hh|hh <;> rw [hh,ite_eq_right hy] <;> decide

lemma affine_count (F : K[X]) :
    (∑ x : K, quadraticChar K (F.eval x)) =
      (Fintype.card K : ℤ) - (zerosOf F).card - 2*(dark F).card := by
  conv_lhs => arg 2; ext x; rw [single_count]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum]
  simp only [sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one,zerosOf,dark]

lemma infinity_count (H : Shape F k δ) :
    (if δ=0 then quadraticChar K F.leadingCoeff else 0) =
      (1:ℤ)-δ-2*(flag F δ : ℤ) := by
  have h := H.cap
  unfold flag
  by_cases hδ : δ=0
  · rw [ite_eq_left hδ,single_count F.leadingCoeff,ite_eq_right (leadingCoeff_ne_zero.mpr H.free.ne_zero)]
    simp only [hδ,true_and,Nat.cast_zero]
    split <;> simp
  rw [ite_eq_right hδ,ite_eq_right fun hv => hδ hv.1,show δ = 1 by omega]
  simp

lemma count_total (H : Shape F k δ) :
    total F δ = (Fintype.card K:ℤ)+1-(zerosOf F).card-δ-2*((dark F).card+flag F δ) := by
  rw [total,affine_count,infinity_count H]
  ring
end PaleyWeil

end

/-! Agreement of the positive evaluations on both graphs. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

namespace SquareField

variable (L : SquareField K q d)

lemma agree (H : Shape F k δ) (i : Bool) {z : K} (hz : z ∉ dark (L.side F i)) :
    ((L.deck H).root i).eval z = ((L.deck H).root (!i)).eval (z^q) := by
  have hx : IsSquare ((L.side F i).eval z) := Classical.byContradiction fun h => hz ((dark_iff _ _).mpr h)
  change ((L.side F i)^d).eval z = ((L.side F (!i))^d).eval (z^q)
  rw [eval_pow,eval_pow,← L.side_bar,L.bar_eval,L.fixed hx]

omit [DecidableEq K] in
lemma root_degree (H : Shape F k δ) (i : Bool) :
    ((L.deck H).root i).natDegree+d*δ = (q+1)*k := by
  change ((L.side F i)^d).natDegree+d*δ=_
  rw [natDegree_pow,← mul_add,(L.side_shape H i).degree,L.half]
  ring

lemma agree_top (H : Shape F k δ) (i : Bool) (hz : flag F δ = 0) :
    ((L.deck H).root i).coeff ((q+1)*k) = ((L.deck H).root (!i)).coeff ((q+1)*k) := by
  have h₁ := L.root_degree H i
  have h₂ := L.root_degree H (!i)
  by_cases he : δ=0
  · subst δ
    rw [mul_zero,add_zero] at h₁ h₂
    have hs : ((L.deck H).root i).leadingCoeff = ((L.deck H).root (!i)).leadingCoeff := by
      change ((L.side F i)^d).leadingCoeff = ((L.side F (!i))^d).leadingCoeff
      rw [leadingCoeff_pow,leadingCoeff_pow,← L.side_bar,L.bar_leading,L.fixed (L.side_lead hz i)]
    rw [← h₁,coeff_natDegree,hs, h₁,← h₂,coeff_natDegree]
  have hd := Nat.mul_pos L.pos (Nat.pos_of_ne_zero he)
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

lemma provide_side (H : Shape F k δ) (i : Bool) :
    Nonempty ((L.deck H).Side i (F.natDegree-(zerosOf F).card) (dark F).card (flag F δ)) := by
  obtain ⟨J,hm,hn,hd,hj⟩ := L.remote_side H i
  refine ⟨⟨J,branch (dark (L.side F i)),hm,branch_monic _,hj,
    (branch_deg _).trans (L.side_dark F i),hn,L.deck_div H i hd,?_,?_,L.agree_top H i⟩⟩
  · exact hd.trans (dvd_pow_self _ L.pos.ne')
  intro z
  by_cases he : z ∈ dark (L.side F i)
  · rw [(branch_eval _ _).mpr he,mul_zero,mul_zero]
  rw [L.agree H i he]

end SquareField
end PaleyWeil

end
