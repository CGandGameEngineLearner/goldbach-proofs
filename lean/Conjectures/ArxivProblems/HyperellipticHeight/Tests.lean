import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Orders

/-!
# Tests with compatible signs

Choose two auxiliary polynomials with coprime excess factors for the
first graph and transport them to the other graph. Their values on the
finite intersections and their leading coefficients are prescribed.
-/

/-! Two monic weights with a common residue and no common factor. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

omit [Fintype K] in
lemma branch_monic (S : Finset K) : (branch S).Monic := by
  exact monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x

omit [Fintype K] in
lemma branch_eval (S : Finset K) (x : K) : (branch S).eval x = 0 ↔ x ∈ S := by
  simp [branch,eval_prod,prod_eq_zero_iff,sub_eq_zero]

omit [Fintype K] in
lemma add_lower {P Q : K[X]} (hm : P.Monic) (hl : Q.natDegree < P.natDegree) :
    (P+Q).Monic ∧ (P+Q).natDegree = P.natDegree :=
  ⟨hm.add_of_left (degree_lt_degree hl),natDegree_add_eq_left_of_natDegree_lt hl⟩

/-- Two relatively prime monic auxiliaries of a prescribed degree, both
1 on the field and also modulo the branch factor. -/
lemma auxiliary_pair (hm : J.Monic) (hR : Fintype.card K + J.natDegree < r) :
    ∃ R R' : K[X], R.Monic ∧ R'.Monic ∧ R.natDegree=r ∧ R'.natDegree=r ∧
      (∀ x, R.eval x=1) ∧ (∀ x, R'.eval x=1) ∧ IsCoprime R R' ∧ IsCoprime R J := by
  let P := branch (univ : Finset K)
  have hP : P.Monic := branch_monic _
  let D := P*J
  have hD : D.Monic := hP.mul hm
  have hd : D.natDegree < r := by
    rw [show D.natDegree = _ from natDegree_mul hP.ne_zero hm.ne_zero]
    simpa only [P,branch_deg,card_univ] using hR
  let M : K[X] := X^(r-D.natDegree)
  have hM : M.Monic := monic_X_pow _
  have hg : (M*D).natDegree=r := by
    rw [natDegree_mul hM.ne_zero hD.ne_zero,show M.natDegree = _ from natDegree_X_pow _,
      Nat.sub_add_cancel hd.le]
  let R := M*D+1
  obtain ⟨hr,he⟩ := add_lower (Q := 1) (hM.mul hD)
    (by rw [natDegree_one,hg];omega)
  have hdeg : R.natDegree=r := he.trans hg
  obtain ⟨hr',he'⟩ := add_lower (Q := D) hr (by change D.natDegree < R.natDegree;omega)
  have hz (x : K) : D.eval x = 0 := by
    rw [show D = P*J by rfl,eval_mul,(branch_eval univ x).mpr (mem_univ _),zero_mul]
  have hrz (x : K) : R.eval x = 1 := by simp only [R,eval_add,eval_mul,hz,mul_zero,eval_one,zero_add]
  refine ⟨R,R+D,hr,hr',hdeg,he'.trans hdeg,hrz,
    fun x => by rw [eval_add,hrz,hz,add_zero],?_,?_⟩
  · refine ⟨1+M,-M,?_⟩
    unfold R
    ring
  refine ⟨1,-(M*P),?_⟩
  unfold R D
  ring
end PaleyWeil

end

/-! Lifting the weight on the opposite graph. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

/-- On the other graph we can prescribe a factor
without field roots and still match every evaluation and leading term. -/
lemma reverse_weight (hc : Fintype.card K = q*q) (hq : 1 < q)
    (hm : J.Monic) (hn : ∀ x : K, J.eval x ≠ 0)
    (hw : q*q+(q*q-1)*J.natDegree+B.natDegree*q < r) :
    ∃ V : K[X], V.Monic ∧ V.natDegree = r ∧ J ∣ V ∧
      ∀ x : K, V.eval (x^q) = B.eval x := by
  let n := q*q-1
  let a := r - n*J.natDegree
  let P := branch (univ : Finset K)
  let M := P*X^(a-q*q)
  have hP : P.Monic := branch_monic _
  have hM : M.Monic := hP.mul (monic_X_pow _)
  have hQ : q*q ≤ a := by unfold a n;omega
  have he : M.natDegree = a := by
    rw [show M.natDegree = _ from natDegree_mul hP.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    unfold P
    rw [branch_deg,card_univ,hc,Nat.add_sub_of_le hQ]
  have ht : (B.comp (X^q)).natDegree < M.natDegree := by
    rw [he,natDegree_comp,natDegree_X_pow]
    unfold a n
    omega
  obtain ⟨hm',he'⟩ := add_lower hM ht
  have hF := hm.pow n
  refine ⟨J^n*(M+B.comp (X^q)),hF.mul hm',?_,?_,?_⟩
  · rw [natDegree_mul hF.ne_zero hm'.ne_zero,he',he,natDegree_pow]
    unfold a n
    omega
  · apply dvd_mul_of_dvd_left
    apply dvd_pow_self
    have ht' := one_lt_mul_of_lt_of_le hq hq.le
    unfold n
    omega
  intro x
  have hz : P.eval (x^q) = 0 := (branch_eval _ _).mpr (mem_univ _)
  have h1 : J.eval (x^q) ^ n = 1 := by
    unfold n
    rw [← hc]
    exact FiniteField.pow_card_sub_one_eq_one _ (hn _)
  have h2 : (x^q)^q = x := by rw [← pow_mul,← hc,FiniteField.pow_card]
  rw [eval_mul,eval_pow,h1,one_mul,eval_add,eval_comp,eval_pow,eval_X,h2]
  unfold M
  rw [eval_mul,hz,zero_mul,zero_add]
end PaleyWeil

end

/-! Interpolation with mandatory vanishing on a vertical divisor. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

omit [Fintype K] in
lemma reverse_C (q : ℕ) (J : K[X]) :
    collapse q (swap (C J)) = J.comp (X^q) := by
  rw [swap_C]
  change (J.map C).eval (X^q) = J.comp (X^q)
  rw [eval_map]
  rfl

omit [Fintype K] in
lemma reverse_monic (hq : 0 < q) (hm : J.Monic) :
    (J.comp (X^q)).Monic := by
  rw [Monic,leadingCoeff_comp (by rw [natDegree_X_pow]; omega),hm.leadingCoeff,
    (monic_X_pow _).leadingCoeff,one_pow,one_mul]

omit [Fintype K] in
lemma drop_monic {a n : ℕ} (hm : J.Monic) (he : J.natDegree + a = n)
    (hg : (J*G).natDegree ≤ n) :
    G.natDegree ≤ a ∧ G.coeff a = (J*G).coeff n := by
  have hs : G.natDegree ≤ a := by
    by_cases h : G=0
    · simp [h]
    rw [natDegree_mul hm.ne_zero h] at hg
    omega
  exact ⟨hs,by rw [← he,coeff_mul_add_eq_of_natDegree_le le_rfl hs,
    coeff_natDegree,hm.leadingCoeff,one_mul]⟩

lemma wall_lift (hc : Fintype.card K = q*q) (hq : 1 < q)
    (hm : J.Monic) (hl : q + J.natDegree ≤ l)
    (hf : F.natDegree ≤ (q+1)*l) (hg : G.natDegree ≤ (q+1)*l)
    (hv : ∀ x, F.eval x = G.eval (x^q))
    (ht : F.coeff ((q+1)*l) = G.coeff ((q+1)*l))
    (hz : ∀ x : K, J.eval x ≠ 0)
    (h₁ : J ∣ F) (h₂ : J.comp (X^q) ∣ G) :
    ∃ P : K[X][Y], P ∈ box K l ∧ collapse q P = F ∧ collapse q (swap P) = G ∧ C J ∣ P := by
  obtain ⟨f,rfl⟩ := h₁
  obtain ⟨g,rfl⟩ := h₂
  let a := l-J.natDegree
  have he : J.natDegree + (a+q*l) = (q+1)*l := by
    unfold a
    rw [add_mul,one_mul]
    omega
  have he' : (J.comp (X^q)).natDegree + (l+q*a) = (q+1)*l := by
    rw [natDegree_comp,natDegree_X_pow]
    have ha : J.natDegree + a = l := by unfold a;omega
    linarith only [congrArg (fun i => q*i) ha]
  obtain ⟨hf',tf⟩ := drop_monic hm he hf
  obtain ⟨hg',tg⟩ := drop_monic (reverse_monic (by omega) hm) he' hg
  have eq (x : K) : f.eval x = g.eval (x^q) := by
    apply mul_left_cancel₀ (hz x)
    have hh := hv x
    rwa [eval_mul,eval_mul,eval_comp,eval_X_pow,← pow_mul,← hc,FiniteField.pow_card] at hh
  obtain ⟨P,hP,hfP,hgP⟩ := two_graphs hc hq (show q ≤ a by unfold a;omega)
    (by omega : q ≤ l) hf' hg' eq (tf.trans (ht.trans tg.symm))
  refine ⟨C J*P,?_,by rw [map_mul,collapse_C,hfP],by rw [map_mul,map_mul,reverse_C,hgP],
    dvd_mul_right _ _⟩
  exact ((rect_C J).mul hP).widen (by unfold a;omega) (by omega)
end PaleyWeil

end

/-! Two directions of the same interpolation problem. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k h r b u l : ℕ}

lemma turn_box (i : Bool) {P : K[X][Y]} (hp : P ∈ box K l) :
    orient i P ∈ box K l := by
  cases i
  · exact hp
  exact (show Rect P l l from hp).flip

lemma turn_read (q : ℕ) (i : Bool) (P : K[X][Y]) :
    readAt q i (orient i P) = collapse q P := by
  change collapse q (orient i (orient i P)) = _
  rw [turn_twice]

lemma turn_other (q : ℕ) (i : Bool) (P : K[X][Y]) :
    readAt q (!i) (orient i P) = collapse q (swap P) := by
  cases i <;> rfl

lemma turn_away (i : Bool) (q : ℕ) {J : K[X]} (hm : J.Monic) (hq : 0 < q) :
    Away q (orient i (C J)) := by
  intro j
  by_cases e : j=i
  · rw [e,turn_read,collapse_C]
    exact hm.ne_zero
  have hi : j=(!i) := by cases i <;> cases j <;> simp_all
  rw [hi,turn_other,reverse_C]
  exact (reverse_monic hq hm).ne_zero

lemma slot {R : K[X]} (hm : R.Monic) (hn : R.natDegree + u = l) :
    R.coeff l = if u=0 then 1 else 0 := by
  split
  · rw [show l=R.natDegree by omega,coeff_natDegree,hm.leadingCoeff]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Space for simultaneous interpolation. The flag u removes the term
at infinity when that fiber is bad. -/
structure Window (q k l h r b u : ℕ) : Prop where
  large : q+1 ≤ l
  room : q+k+h ≤ l
  size : q*q+h+(q*q-1)*(h*q)+b*q < r
  width : b+r+u=(q+1)*(l-k)

lemma Window.obtain_large (q k h b u : ℕ) :
    ∃ l r : ℕ, Window q k l h r b u := by
  let w := q*q+h+(q*q-1)*(h*q)+b*q
  let m := w+q+h+1+b+u
  have ht : m ≤ (q+1)*m := by rw [add_mul,one_mul];omega
  refine ⟨m+k,(q+1)*m-b-u,?_,?_,?_,?_⟩
  · unfold m;omega
  · unfold m;omega
  · change w < (q+1)*m-b-u
    have hw : w+b+u < m := by unfold m;omega
    omega
  rw [Nat.add_sub_cancel]
  have hw : b+u < m := by unfold m;omega
  omega

namespace Deck

variable {A : Deck K q k} {i : Bool}

structure Side (A : Deck K q k) (i : Bool) (h b u : ℕ) where
  J : K[X]
  B : K[X]
  monicJ : J.Monic
  monicB : B.Monic
  degreeJ : J.natDegree=h
  degreeB : B.natDegree=b
  nz : ∀ x, J.eval x ≠ 0
  rad : orient i (C J) ∣ A.U
  div : J ∣ A.root i
  glue : ∀ x : K, (A.root i).eval x * B.eval x =
    (A.root (!i)).eval (x^q) * B.eval x
  lead : u=0 → (A.root i).coeff ((q+1)*k) = (A.root (!i)).coeff ((q+1)*k)

end Deck
end PaleyWeil

end

/-! Forming the quadratic pair from two simultaneous interpolations. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

namespace Deck

variable {A : Deck K q k} {i : Bool} {S : A.Side i h b u}

lemma test_eval (A : Deck K q k) (i : Bool) (H : Rad A.U)
    (hn : readAt q i H.im ≠ 0)
    (he : readAt q i H.re = A.root i * readAt q i H.im) :
    (A.probe i H ≠ 0 ∧ A.probe i (star H) = 0) ∧
    A.probe i H = 2*(A.root i * readAt q i H.im) := by
  have hp : A.probe i H = 2*(A.root i * readAt q i H.im) := by
    rw [probe_def,he,two_mul]
  refine ⟨⟨hp.symm ▸ mul_ne_zero A.two (mul_ne_zero (A.nz i) hn),?_⟩,hp⟩
  change atRoot _ _ (A.eq i) (star H) = 0
  rw [atRoot_star,he,sub_self]

lemma other_index {i j : Bool} (h : j ≠ i) : j=(!i) := by cases i <;> cases j <;> simp_all

lemma turn_dvd (i : Bool) {P Q : K[X][Y]} (hp : Q ∣ P) : orient i Q ∣ orient i P := by
  obtain ⟨V,hv⟩ := hp
  exact ⟨orient i V,by rw [hv,map_mul]⟩

lemma assemble (A : Deck K q k) (i : Bool) {P Q : K[X][Y]} {J M N : K[X]}
    (hk : k ≤ l) (hp : P ∈ box K l) (hq : Q ∈ box K (l-k))
    (hm : M ≠ 0) (hn : N ≠ 0)
    (h₁ : collapse q P = A.root i*M) (h₂ : collapse q (swap P) = A.root (!i)*N)
    (h₃ : collapse q Q = M) (h₄ : collapse q (swap Q) = N)
    (hd : C J ∣ P) :
    ∃ H : Rad A.U, A.Test H ∧ A.Fits l H ∧ orient i (C J) ∣ H.re ∧
      A.probe i H = 2*(A.root i*M) := by
  let H : Rad A.U := ⟨orient i P,orient i Q⟩
  have hi : readAt q i H.im = M := (turn_read q i Q).trans h₃
  have hi' : readAt q (!i) H.im = N := (turn_other q i Q).trans h₄
  have hf := A.test_eval i H (by rwa [hi]) (by rw [hi];exact (turn_read q i P).trans h₁)
  have hg := A.test_eval (!i) H (by rwa [hi']) (by rw [hi'];exact (turn_other q i P).trans h₂)
  refine ⟨H,?_,⟨hk,turn_box i hp,turn_box i hq⟩,?_,by rw [hf.2,hi]⟩
  case refine_2 =>
    change orient i (C J) ∣ orient i P
    exact turn_dvd i hd
  intro j
  by_cases he : j=i
  · rw [he];exact hf.1
  rw [other_index he]
  exact hg.1

end Deck
end PaleyWeil

end

/-! Lifting both components while accounting for the top coefficient. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

namespace Deck

variable {A : Deck K q k} {i : Bool} {S : A.Side i h b u}

lemma pair_lift [Fintype K] (hc : Fintype.card K = q*q)
    (S : A.Side i h b u) (w : Window q k l h r b u)
    {M N : K[X]} (hm : M.Monic) (hn : N.Monic)
    (da : M.natDegree+u=(q+1)*(l-k)) (db : N.natDegree+u=(q+1)*(l-k))
    (h₁ : ∀ x : K, M.eval x=S.B.eval x) (h₂ : ∀ x : K, N.eval (x^q)=S.B.eval x)
    (hd : S.J.comp (X^q) ∣ N) :
    ∃ H : Rad A.U, A.Test H ∧ A.Fits l H ∧ orient i (C S.J) ∣ H.re ∧
      A.probe i H = 2*(A.root i*M) := by
  have hw := w.room
  have eq : l-k+q*(l-k)=(q+1)*(l-k) := by ring
  have ha : M.natDegree ≤ (q+1)*(l-k) := by omega
  have hb : N.natDegree ≤ (q+1)*(l-k) := by omega
  obtain ⟨Q,hQ,hmQ,hnQ⟩ := two_graphs hc A.big (by omega : q ≤ l-k) (by omega : q ≤ l-k)
    (show M.natDegree ≤ _ by omega) (show N.natDegree ≤ _ by omega)
    (fun x => (h₁ x).trans (h₂ x).symm) (by rw [eq,slot hm da,slot hn db])
  have eq' : (q+1)*k+(q+1)*(l-k)=(q+1)*l := by rw [← mul_add,Nat.add_sub_of_le (by omega)]
  have de : (A.root i*M).natDegree ≤ (q+1)*l :=
    natDegree_mul_le.trans ((Nat.add_le_add (A.deg i) ha).trans_eq eq')
  have df : (A.root (!i)*N).natDegree ≤ (q+1)*l :=
    natDegree_mul_le.trans ((Nat.add_le_add (A.deg _) hb).trans_eq eq')
  have clause : (A.root i*M).coeff ((q+1)*l) = (A.root (!i)*N).coeff ((q+1)*l) := by
    rw [← eq',coeff_mul_add_eq_of_natDegree_le (A.deg i) ha,
      coeff_mul_add_eq_of_natDegree_le (A.deg _) hb,slot hm da,slot hn db]
    split
    · rw [S.lead (by assumption)]
    rw [mul_zero,mul_zero]
  obtain ⟨P,hP,hmP,hnP,hjp⟩ := wall_lift hc A.big S.monicJ (by rw [S.degreeJ];omega)
    de df (fun x => by rw [eval_mul,eval_mul,h₁,h₂,S.glue]) clause S.nz
    (dvd_mul_of_dvd_left S.div _) (dvd_mul_of_dvd_right hd _)
  exact assemble A i (by omega) hP hQ hm.ne_zero hn.ne_zero hmP hnP hmQ hnQ hjp

end Deck
end PaleyWeil

end

/-! The two input samples required by the linear count. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

namespace Deck

variable {A : Deck K q k} {i : Bool} {S : A.Side i h b u}

lemma Side.sample [Fintype K] (hc : Fintype.card K=q*q)
    (S : A.Side i h b u) (w : Window q k l h r b u) :
    Nonempty (A.Sample i l h r) := by
  have hsize := w.size
  obtain ⟨R,R',h₁,h₂,d₁,d₂,a₁,a₂,hr,hrj⟩ := auxiliary_pair S.monicJ
    (r := r) (by rw [hc,S.degreeJ];omega)
  have hQ : 0 < q := lt_trans Nat.zero_lt_one A.big
  have hn (x : K) : (S.J.comp (X^q)).eval x ≠ 0 := by
    rw [eval_comp];exact S.nz _
  obtain ⟨N,hN,dN,hj,ha⟩ := reverse_weight (B := S.B) (r := b+r) hc A.big
    (reverse_monic hQ S.monicJ) hn
    (by rw [natDegree_comp,natDegree_X_pow,S.degreeB,S.degreeJ];omega)
  have test (U : K[X]) (hm : U.Monic) (hd : U.natDegree = r) (he : ∀ x, U.eval x=1) :
      ∃ H : Rad A.U, A.Test H ∧ A.Fits l H ∧ orient i (C S.J) ∣ H.re ∧
        A.probe i H = 2*(A.root i*S.B)*U := by
    have hh : (S.B*U).natDegree+u=(q+1)*(l-k) := by
      rw [natDegree_mul S.monicB.ne_zero hm.ne_zero,S.degreeB,hd,w.width]
    obtain ⟨H,ht,hf,hg,hv⟩ := pair_lift hc S w (S.monicB.mul hm) hN hh
      (by rw [dN,w.width]) (fun x => by rw [eval_mul,he,mul_one]) ha hj
    exact ⟨H,ht,hf,hg,by rw [hv];ring⟩
  obtain ⟨V,hv,fv,gv,pv⟩ := test _ h₁ d₁ a₁
  obtain ⟨W,hw,_,_,pw⟩ := test _ h₂ d₂ a₂
  have hd := (turn_read q i (C S.J)).trans (collapse_C q S.J)
  exact ⟨⟨V,W,hv,hw,fv,orient i (C S.J),turn_away i q S.monicJ hQ,
    S.rad,gv,by rw [hd];exact S.div,by rw [hd,S.degreeJ],by rw [hd];exact S.nz,
    R,R',2*(A.root i*S.B),hr,by rw [hd];exact hrj,pv,pw,d₁,
    fun x => by rw [a₁];exact one_ne_zero⟩⟩

end Deck
end PaleyWeil

end

/-! Joining the positive graphs at nonbad fibers and at infinity. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k h r b u l d : ℕ}
variable {J B F G : K[X]}

namespace Deck

variable {A : Deck K q k} {i : Bool} {S : A.Side i h b u}

variable {t x a : ℕ}

lemma probe_share (A : Deck K q k) (H : Rad A.U)
    {z : K} (hz : (z^q)^q = z)
    (hs : (A.root false).eval (z^q) = (A.root true).eval z) :
    (A.probe false H).eval (z^q) = (A.probe true H).eval z := by
  have hh (P : K[X][Y]) : (collapse q P).eval (z^q) = (collapse q (swap P)).eval z := by
    simpa only [hz] using graph_share P (congrArg (· ^ q) hz)
  rw [probe_def,probe_def,eval_add,eval_mul,eval_add,eval_mul,hs,read_first,read_first,hh,hh]
  rfl

lemma probe_leading {H : Rad A.U} (hf : A.Fits a H)
    (ht : (A.root false).coeff ((q+1)*k) = (A.root true).coeff ((q+1)*k)) :
    (A.probe false H).coeff ((q+1)*a) = (A.probe true H).coeff ((q+1)*a) := by
  have hs {P : K[X][Y]} {n : ℕ} (hp : P ∈ box K n) :
      (readAt q false P).coeff ((q+1)*n) = (readAt q true P).coeff ((q+1)*n) := by
    rw [show (q+1)*n=n+q*n by ring]
    exact (show Rect P n n from hp).share (lt_trans Nat.zero_lt_one A.big)
  have hm (i : Bool) : (A.root i * readAt q i H.im).coeff ((q+1)*a) =
      (A.root i).coeff ((q+1)*k) * (readAt q i H.im).coeff ((q+1)*(a-k)) := by
    have h₀ := coeff_mul_add_eq_of_natDegree_le (A.deg i) (read_box hf.snd q i)
    rwa [← Nat.mul_add,Nat.add_sub_of_le hf.lo] at h₀
  rw [probe_def,probe_def,coeff_add,coeff_add,hm,hm,ht,hs hf.fst,hs hf.snd]

structure Census (A : Deck K q k) (h b u x : ℕ) where
  sides : ∀ i, A.Side i h b u
  common : Finset K
  size : common.card + b = q*q
  share : ∀ z ∈ common, (A.root false).eval (z^q) = (A.root true).eval z
  cap : u ≤ 1
  excess : 2*(b+u)+2*k*(q+1)+x=(q+1)*(q+1)+h

lemma Census.data [Fintype K] (hc : Fintype.card K=q*q)
    (H : A.Census h b u x) (w : Window q k l h r b u) :
    Nonempty (A.Data l h r (H.common.card+1-u)) := by
  have hu := H.cap
  refine ⟨⟨w.large,fun i => Classical.choice ((H.sides i).sample hc w),
    H.common,?_,by omega,?_⟩⟩
  · intro z hz T he
    have hx : (z^q)^q = z := by rw [← pow_mul,← hc,FiniteField.pow_card]
    rw [← A.probe_share T hx (H.share z hz),he,eval_zero]
  intro ht
  exact ⟨by omega,fun hf => probe_leading hf ((H.sides false).lead (by omega))⟩

end Deck
end PaleyWeil

end
