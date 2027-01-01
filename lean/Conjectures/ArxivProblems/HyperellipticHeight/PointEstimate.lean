import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Evaluation

/-!
# The quadratic character bound and its equality case

Pair the signs by a nonsquare twist. At the positive extreme the
count forces a primitive norm identity, whose exponent can be halved
when the branch-line signs agree.
-/

/-! Polynomial bound and exact norm at the upper extreme. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

def bound (q k : ℕ) : ℤ := (2*(k:ℤ)-2)*q

namespace SquareField

variable (L : SquareField K q d)

include L in
lemma count_identity (H : Shape F k δ) (he : total F δ = bound q k + x) :
    2*((dark F).card+flag F δ)+2*k*(q+1)+x =
      (q+1)*(q+1)+(F.natDegree-(zerosOf F).card) := by
  obtain ⟨J,_,_,_,hd⟩ := remote H.free
  rw [count_total H,L.card,bound] at he
  have hh := congrArg (fun n : ℕ => (n:ℤ)) H.degree
  zify [show (zerosOf F).card ≤ F.natDegree by omega]
  push_cast at he hh
  linarith only [he,hh]

lemma census (H : Shape F k δ) (he : total F δ=bound q k+x) :
    Nonempty ((L.deck H).Census
      (F.natDegree-(zerosOf F).card) (dark F).card (flag F δ) x) := by
  let D := dark (L.side F true)
  refine ⟨⟨fun i => Classical.choice (L.provide_side H i),univ \ D,?_,?_,
    flag_cap F δ,L.count_identity H he⟩⟩
  · rw [← L.side_dark F true,card_sdiff_add_card_eq_card (subset_univ _),card_univ,L.card]
  intro z hz
  exact (L.agree H true (mem_sdiff.mp hz).2).symm

lemma saturated (H : Shape F k δ) (he : total F δ=bound q k+x) :
    x=0 ∧ ∃ v : ℕ, 0 < v ∧ ∃ W : Rad (grid F (L.bar F)),
      PrimitivePair W ∧ W.norm = cross K q ^ v := by
  obtain ⟨D⟩ := L.census H he
  exact D.conclusion L.card L.half (grid_free H.free (L.bar_free H.free))
    (grid_large H.lower _)

include L in
lemma upper (H : Shape F k δ) : total F δ ≤ bound q k := by
  by_contra! hn
  have hh : total F δ = bound q k + (↑(total F δ - bound q k).toNat : ℤ) := by omega
  have hx := (L.saturated H hh).1
  omega

end SquareField
end PaleyWeil

end

/-! Both signs of the genus bound for arbitrary branch splitting. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

omit [Fintype K] [DecidableEq K] in
lemma Shape.scale (H : Shape F k δ) {a : K} (ha : a ≠ 0) : Shape (C a*F) k δ := by
  have hu := (isUnit_iff_ne_zero.mpr ha).map C
  refine ⟨?_,H.pos,H.cap,by rw [natDegree_C_mul ha,H.degree]⟩
  intro d hd
  exact H.free d ((hu.dvd_mul_left).mp hd)

lemma total_scale (F : K[X]) (δ : ℕ) (a : K) :
    total (C a*F) δ = quadraticChar K a * total F δ := by
  unfold total
  rw [mul_add,mul_sum]
  simp only [eval_mul,eval_C,map_mul,leadingCoeff_mul,leadingCoeff_C]
  split <;> simp

lemma zeros_scale (F : K[X]) {a : K} (ha : a ≠ 0) : zerosOf (C a*F) = zerosOf F := by
  ext z
  simp only [zeros_iff,eval_mul,eval_C,mul_eq_zero,ha,false_or]

namespace SquareField

variable (L : SquareField K q d)

include L in
lemma positive_twist (F : K[X]) (δ : ℕ) :
    ∃ a : K, a ≠ 0 ∧ total (C a * F) δ = |total F δ| := by
  rcases le_total 0 (total F δ) with h|h
  · exact ⟨1,one_ne_zero,by rw [map_one,one_mul,abs_of_nonneg h]⟩
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := K) L.odd
  have hn : a ≠ 0 := fun he => by rw [he,quadraticChar_zero] at ha;omega
  exact ⟨a,hn,by rw [total_scale,ha,neg_one_mul,abs_of_nonpos h]⟩

include L in
theorem point_bound (H : Shape F k δ) : |total F δ| ≤ bound q k := by
  obtain ⟨a,ha,h⟩ := L.positive_twist F δ
  rw [← h]
  exact L.upper (H.scale ha)

end SquareField
end PaleyWeil

end

/-! The exact norm identity is nontrivial along each graph. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

/-- A norm identity that is primitive along the two graphs. -/
def CrossNorm (q v : ℕ) (F G : K[X]) :=
  ∃ A B : K[X][Y], Away q A ∧ A^2-grid F G*B^2 = cross K q ^ v

lemma read_zero_dvd (i : Bool) (h : readAt q i A = 0) : orient i (axis K q) ∣ A := by
  have hd := axis_dvd.mpr (show collapse q (orient i A) = 0 from h)
  have he := Deck.turn_dvd i hd
  rwa [turn_twice] at he

lemma axis_nonunit (i : Bool) : ¬ IsUnit (orient i (axis K q)) := by
  intro h
  have he := h.map (orient i)
  rw [turn_twice] at he
  exact not_isUnit_X_sub_C _ he

lemma read_vanish (i : Bool) : readAt q i (cross K q) = 0 := by
  cases i
  · exact (graph_zero K q).1
  exact (graph_zero K q).2

lemma Deck.as_norm {L : Deck K q k} {H : Rad L.U}
    (hv : 0 < v) (hp : PrimitivePair H) (he : H.norm=cross K q ^ v) :
    Away q H.re := by
  intro i h
  have hh := congrArg (readAt q i) he
  rw [norm_pair,map_sub,map_mul,map_pow,map_pow,map_pow,read_vanish,
    zero_pow hv.ne',h,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero,← L.eq] at hh
  have hi := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (L.nz i)))
  exact axis_nonunit i (hp (read_zero_dvd i h) (read_zero_dvd i hi))

namespace SquareField

variable [Fintype K] [DecidableEq K] (L : SquareField K q d)

lemma exact_norm {δ : ℕ} (H : Shape F k δ) (he : total F δ = bound q k) :
    ∃ v, 0 < v ∧ CrossNorm q v F (L.bar F) := by
  obtain ⟨v,hv,W,hw,hn⟩ := (L.saturated H (x := 0) (by simpa)).2
  exact ⟨v,hv,W.re,W.im,Deck.as_norm (L := L.deck H) hv hw hn,(norm_pair W).symm.trans hn⟩

end SquareField
end PaleyWeil

end

/-! Square extraction and coprimality of the conjugate factors. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

lemma square_unit [IsAlgClosed K] (h : IsUnit A) :
    ∃ Z : K[X][Y], Z^2 = A := by
  obtain ⟨p,hp,rfl⟩ := Polynomial.isUnit_iff.mp h
  obtain ⟨a,_,rfl⟩ := Polynomial.isUnit_iff.mp hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  exact ⟨C (C x),by rw [← map_pow,← map_pow,hx]⟩

lemma square_factor [IsAlgClosed K] {D : K[X][Y]} (hr : IsRelPrime A B) (hh : A*B=D^2) :
    ∃ Z : K[X][Y], Z^2 = A := by
  let := UniqueFactorizationMonoid.toGCDMonoid K[X][Y]
  obtain ⟨P,hP⟩ := exists_associated_pow_of_mul_eq_pow (hr (gcd_dvd_left A B)
    (gcd_dvd_right A B)) hh
  obtain ⟨u,hu⟩ := hP
  obtain ⟨Z,hZ⟩ := square_unit u.isUnit
  exact ⟨P*Z,by rw [mul_pow,hZ,hu]⟩

lemma Away.divisor (ha : Away q A) (hd : B ∣ A) : Away q B := by
  obtain ⟨D,rfl⟩ := hd
  intro i h
  exact ha i (by rw [map_mul,h,zero_mul])

lemma Away.power_coprime (ha : Away q A) (hq : 1 < q) (w : ℕ) :
    IsRelPrime A (cross K q ^ w) := by
  intro D hd he
  exact isUnit_of_dvd_one ((ha.divisor hd).remove hq
    (show D ∣ cross K q ^ w * 1 by rw [mul_one];exact he))

lemma Away.add (ha : Away q A) (hw : 0 < w) :
    Away q (A+cross K q ^ w) := by
  intro i
  rw [map_add,map_pow,read_vanish,zero_pow hw.ne',add_zero]
  exact ha i

lemma Away.partners (ha : Away q A) (ht : IsUnit (2:K[X][Y]))
    (hq : 1 < q) (hw : 0 < w) :
    IsRelPrime (A+cross K q ^ w) (A-cross K q ^ w) := by
  intro D hd he
  apply (ha.add hw).power_coprime hq w hd
  have hm := dvd_sub hd he
  rw [show A+cross K q ^ w-(A-cross K q ^ w) = 2*(cross K q ^ w) by ring] at hm
  exact ht.dvd_mul_left.mp hm
end PaleyWeil

end

/-! Halving the order once the sign on the branch lines is fixed. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

lemma half_equation [IsAlgClosed K] (hq : 1 < q) (ht : IsUnit (2:K[X][Y]))
    (hw : 0 < w) (hu : grid F G ≠ 0) (ha : Away q A)
    (he : A^2-grid F G*B^2 = cross K q ^ (2*w))
    (hd : grid F G ∣ A-cross K q ^ w) :
    CrossNorm q w F G := by
  obtain ⟨D,hD⟩ := hd
  let P := A+cross K q ^ w
  have rel : IsRelPrime P D := by
    intro Z hz hv
    exact ha.partners ht hq hw hz (hv.trans (by rw [hD]; exact dvd_mul_left _ _))
  have hh : P*D=B^2 := by
    apply mul_left_cancel₀ hu
    rw [mul_left_comm,← hD]
    unfold P
    rw [mul_comm 2 w,pow_mul] at he
    linear_combination he
  obtain ⟨U,hU⟩ := square_factor rel hh
  obtain ⟨V,hV⟩ := square_factor rel.symm ((mul_comm D P).trans hh)
  obtain ⟨s,hs⟩ := ht.exists_right_inv
  obtain ⟨Z,hZ⟩ := square_unit (isUnit_iff_exists_inv.mpr ⟨2,(mul_comm s 2).trans hs⟩)
  have hz : IsUnit Z := isUnit_iff_exists_inv.mpr
    ⟨Z*2,by rw [← mul_assoc,← sq,hZ,mul_comm,hs]⟩
  refine ⟨Z*U,Z*V,?_,?_⟩
  · have hp : Away q P := ha.add hw
    have h₁ := hp.divisor (show U ∣ P by rw [← hU,sq];exact dvd_mul_left _ _)
    intro i
    rw [map_mul]
    exact mul_ne_zero (hz.map _).ne_zero (h₁ i)
  rw [mul_pow,mul_pow,hZ,hU,hV]
  calc
    s*P-grid F G*(s*D) = s*(P-grid F G*D) := by ring
    _ = cross K q ^ w := by
      rw [← hD]
      unfold P
      rw [show A+cross K q ^ w-(A-cross K q ^ w)=2*(cross K q ^ w) by ring,
          ← mul_assoc,mul_comm s,hs,one_mul]
end PaleyWeil

end
