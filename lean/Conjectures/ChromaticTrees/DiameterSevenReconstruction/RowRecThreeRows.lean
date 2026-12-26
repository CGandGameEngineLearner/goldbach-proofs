import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecSmall

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecEuler
/-!
# Three rows: clearing logarithmic derivatives

For a monic row A use D_0=A' and
X D_k = C(sum of k-th powers) A + D_(k+1).
Every D_k has degree below the row length. This finite recurrence
translates the weighted moment equalities into one degree bound.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def euler (P : Poly) := X*derivative P

lemma euler_coeff (P : Poly) (i : ℕ) : (euler P).coeff i=(i:ℚ)*P.coeff i := by
  cases i with
  | zero => simp [euler]
  | succ i =>
    rw [euler,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma euler_bound (P : Poly) : (euler P).natDegree≤P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [euler_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

lemma row_cons (i : ℕ) (c : Row) :
    monicRow (i ::ₘ c) = (X-C (reciprocal i))*monicRow c := by
  simp [monicRow]

lemma power_cons (i : ℕ) (c : Row) (k : ℕ) :
    form (reciprocalPower k) (i ::ₘ c)=reciprocal i^k+form (reciprocalPower k) c := by
  simp [form,reciprocalPower]

lemma power_rests (c : Row) :
    ∃ D : ℕ → Poly, D 0=derivative (monicRow c) ∧
      (∀ k, X*D k=C (form (reciprocalPower k) c)*monicRow c+D (k+1)) ∧
      ∀ k, (X*D k).natDegree≤c.card := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [monicRow],by simp [form],by simp⟩
  | cons i c ih =>
    obtain ⟨D,h0,step,deg⟩ := ih
    refine ⟨fun k => C (reciprocal i^k)*monicRow c+(X-C (reciprocal i))*D k,?_,?_,?_⟩
    · simp [h0,row_cons,derivative_mul]
    · intro k
      dsimp only
      rw [power_cons,row_cons,pow_succ,map_add,map_mul]
      linear_combination (X-C (reciprocal i))*step k
    · intro k
      rw [mul_add,mul_left_comm X (X-C (reciprocal i)),Multiset.card_cons]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans
        have h := (natDegree_C_mul_le (reciprocal i^k) (monicRow c)).trans (monicRow_degree c).le
        rw [natDegree_X]; omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X_sub_C]
        have := deg k
        omega

def logNumerator (a b c : ℚ) (P Q R : Poly) : Poly :=
  C a*euler P*Q*R + C b*euler Q*P*R + C c*euler R*P*Q

lemma triple_degree {P Q R : Poly} {p : ℕ} (a : ℚ)
    (hP : P.natDegree≤p) (hQ : Q.natDegree≤p) (hR : R.natDegree≤p) :
    (C a*P*Q*R).natDegree≤3*p := by
  apply natDegree_mul_le.trans
  have h := (natDegree_C_mul_le a P).trans hP
  have he : (C a*P*Q).natDegree ≤ p+p := natDegree_mul_le.trans (Nat.add_le_add h hQ)
  omega

theorem log_bound {P Q R : Row} {p : ℕ} (hP : P.card=p) (hQ : Q.card=p)
    (hR : R.card=p) (a b c : ℚ)
    (mom : ∀ k, k<p → a*form (reciprocalPower k) P+b*form (reciprocalPower k) Q+
      c*form (reciprocalPower k) R=0) :
    (logNumerator a b c (monicRow P) (monicRow Q) (monicRow R)).natDegree≤2*p := by
  obtain ⟨D,d₀,d,hD⟩ := power_rests P
  obtain ⟨E,e₀,e,hE⟩ := power_rests Q
  obtain ⟨F,f₀,f,hF⟩ := power_rests R
  let H := fun k => C a*(X*D k)*monicRow Q*monicRow R +
    C b*(X*E k)*monicRow P*monicRow R + C c*(X*F k)*monicRow P*monicRow Q
  have start : H 0=logNumerator a b c (monicRow P) (monicRow Q) (monicRow R) := by
    simp only [H,d₀,e₀,f₀,logNumerator,euler]
  have step (k : ℕ) (hk : k<p) : X*H k=H (k+1) := by
    have hz := congrArg (C : ℚ →+* Poly) (mom k hk)
    simp only [map_add,map_mul,map_zero] at hz
    unfold H
    linear_combination C a*X*monicRow Q*monicRow R*d k +
      C b*X*monicRow P*monicRow R*e k + C c*X*monicRow P*monicRow Q*f k +
      X*monicRow P*monicRow Q*monicRow R*hz
  have advance (k : ℕ) (hk : k≤p) : X^k*H 0=H k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,ih (by omega),step k hk]
  have hdeg : (H p).natDegree≤3*p := by
    rw [hP] at hD
    rw [hQ] at hE
    rw [hR] at hF
    have p₁ := ((monicRow_degree P).trans hP).le
    have p₂ := ((monicRow_degree Q).trans hQ).le
    have p₃ := ((monicRow_degree R).trans hR).le
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (triple_degree a (hD p) p₂ p₃) (triple_degree b (hE p) p₁ p₃))
      (triple_degree c (hF p) p₁ p₂)
  rw [←start]
  by_cases h : H 0=0
  · simp [h]
  rw [←advance p le_rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) h,natDegree_X_pow] at hdeg
  omega

end D7.RowRec
end

-- Original module D7.RowRecPencil
/-!
# Three rows: a polynomial pencil forced by the product

Write the rows as P+R+a, P+S+b, P and the competing rows as
P+R, P+S, P-c, with a+b+c=0. Their product identity gives
P(aR+bS-ab)=cRS. This avoids exponentiating a formal logarithm.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def weightLine (a b : ℚ) (R S : Poly) := C a*R+C b*S-C (a*b)

structure Pencil (P R S : Poly) (a b c : ℚ) : Prop where
  na : a≠0
  nb : b≠0
  nc : c≠0
  sum : a+b+c=0
  pn : P≠0
  rpos : 0<R.natDegree
  spos : 0<S.natDegree
  rl : R.natDegree<P.natDegree
  sl : S.natDegree<P.natDegree
  identity : (P+R+C a)*(P+S+C b)*P = (P+R)*(P+S)*(P-C c)
  bound : (logNumerator a b c (P+R+C a) (P+S+C b) P).natDegree ≤ 2*P.natDegree

variable {P R S : Poly} {a b c : ℚ}

lemma Pencil.reduced (e : Pencil P R S a b c) :
    P*weightLine a b R S = C c*R*S := by
  have h := congrArg (C : ℚ →+* Poly) e.sum
  simp only [map_add,map_zero] at h
  rw [weightLine,map_mul]
  linear_combination -e.identity + P*(P+R+S)*h

lemma Pencil.r_ne (e : Pencil P R S a b c) : R≠0 :=
  fun hz => (Nat.ne_of_gt e.rpos) (by rw [hz,natDegree_zero])

lemma Pencil.s_ne (e : Pencil P R S a b c) : S≠0 :=
  fun hz => (Nat.ne_of_gt e.spos) (by rw [hz,natDegree_zero])

lemma Pencil.line_ne (e : Pencil P R S a b c) : weightLine a b R S≠0 := by
  intro hz
  have h := e.reduced
  rw [hz,mul_zero] at h
  exact mul_ne_zero (mul_ne_zero (C_eq_zero.not.mpr e.nc) e.r_ne) e.s_ne h.symm

lemma Pencil.degree (e : Pencil P R S a b c) :
    P.natDegree+(weightLine a b R S).natDegree=R.natDegree+S.natDegree := by
  have h := congrArg natDegree e.reduced
  rwa [natDegree_mul e.pn e.line_ne,natDegree_mul (mul_ne_zero
    (C_eq_zero.not.mpr e.nc) e.r_ne) e.s_ne,natDegree_C_mul e.nc] at h

lemma Pencil.equal_degree (e : Pencil P R S a b c) : R.natDegree=S.natDegree := by
  have hd := e.degree
  have h₁ := e.rl
  have h₂ := e.sl
  rw [weightLine,natDegree_sub_C] at hd
  rcases lt_trichotomy R.natDegree S.natDegree with lt|eq|gt
  · rw [natDegree_add_eq_right_of_natDegree_lt (by
      rw [natDegree_C_mul e.na,natDegree_C_mul e.nb]; exact lt),natDegree_C_mul e.nb] at hd
    omega
  · exact eq
  · rw [natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_C_mul e.nb,natDegree_C_mul e.na]; exact gt),natDegree_C_mul e.na] at hd
    omega

def lowPart (a b c : ℚ) (P R S : Poly) :=
  C (a*b)*P + C (a*c)*(P+S+C b) + C (b*c)*(P+R+C a) - C (a*b*c)

def highPart (a b : ℚ) (P R S : Poly) :=
  P*euler (weightLine a b R S) +
    C a*euler R*(S+C b) + C b*euler S*(R+C a)

lemma Pencil.split (e : Pencil P R S a b c) :
    logNumerator a b c (P+R+C a) (P+S+C b) P =
      euler P*lowPart a b c P R S + P*highPart a b P R S := by
  simp only [logNumerator,lowPart,highPart,euler,weightLine,map_add,map_sub,derivative_C,
    derivative_mul,map_mul]
  linear_combination X*derivative P*e.identity

lemma Pencil.low_degree (e : Pencil P R S a b c) :
    (lowPart a b c P R S).natDegree ≤ P.natDegree := by
  rw [lowPart,natDegree_sub_C]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le (natDegree_C_mul_le _ _)
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt e.sl]
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt e.rl]

lemma Pencil.high_degree (e : Pencil P R S a b c) :
    (highPart a b P R S).natDegree ≤ P.natDegree := by
  by_cases hz : highPart a b P R S=0
  · simp [hz]
  have h : (P*highPart a b P R S).natDegree ≤ 2*P.natDegree := by
    rw [eq_sub_of_add_eq' e.split.symm]
    apply sub_degree e.bound
    rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (euler_bound P) e.low_degree)
  rw [natDegree_mul e.pn hz] at h
  omega

end D7.RowRec
end

-- Original module D7.RowRecHalf
/-!
# The degree of the pencil is forced

The coefficient at deg R + deg S in the Euler identity is a nonzero
multiple of deg(aR+bS-ab) - deg R. The bound on that identity forces
the pencil combination to be constant and hence 2 deg R=deg P.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma euler_top (P Q : Poly) :
    (P*euler Q).coeff (P.natDegree+Q.natDegree) =
      P.leadingCoeff * ((Q.natDegree:ℚ)*Q.leadingCoeff) := by
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl (euler_bound Q),euler_coeff,
    coeff_natDegree,coeff_natDegree]

lemma euler_mixed (R S : Poly) (a b : ℚ) (hs : 0<S.natDegree) :
    (C a*euler R*(S+C b)).coeff (R.natDegree+S.natDegree) =
      a*((R.natDegree:ℚ)*R.leadingCoeff)*S.leadingCoeff := by
  rw [coeff_mul_add_eq_of_natDegree_le
    ((natDegree_C_mul_le _ _).trans (euler_bound R)) (natDegree_add_C).le,
    coeff_C_mul,euler_coeff,coeff_add,coeff_C,ite_eq_right hs.ne',add_zero,
    coeff_natDegree,coeff_natDegree]

variable {P R S : Poly} {a b c : ℚ}

lemma Pencil.high_coeff (e : Pencil P R S a b c) :
    (highPart a b P R S).coeff (R.natDegree+S.natDegree) =
      (((weightLine a b R S).natDegree:ℚ)-R.natDegree)*c*R.leadingCoeff*S.leadingCoeff := by
  have hp := congrArg leadingCoeff e.reduced
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C] at hp
  have hr := euler_mixed R S a b e.spos
  have hs := euler_mixed S R b a e.rpos
  rw [Nat.add_comm S.natDegree] at hs
  have hu := euler_top P (weightLine a b R S)
  rw [e.degree] at hu
  rw [highPart,coeff_add,coeff_add,hu,hr,hs,←e.equal_degree]
  linear_combination ((weightLine a b R S).natDegree:ℚ)*hp +
    (R.natDegree:ℚ)*R.leadingCoeff*S.leadingCoeff*e.sum

theorem Pencil.half (e : Pencil P R S a b c) : 2*R.natDegree=P.natDegree := by
  have d := e.degree
  have equal := e.equal_degree
  have lt := e.rl
  by_contra ne
  have hi := e.high_degree.trans_lt (show P.natDegree<R.natDegree+S.natDegree by omega)
  have h := e.high_coeff
  rw [coeff_eq_zero_of_natDegree_lt hi] at h
  have diff : ((weightLine a b R S).natDegree:ℚ)≠R.natDegree :=
    Nat.cast_injective.ne (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr diff) e.nc)
    (leadingCoeff_ne_zero.mpr e.r_ne)) (leadingCoeff_ne_zero.mpr e.s_ne) h.symm

end D7.RowRec
end

-- Original module D7.RowRecTriData
/-!
# Three residual rows and their missing constants

The residual pairs have no common row. Equal monic records between two
pairs would put two entire rows of labels into the third opposite row.
The next reciprocal moment measures the actual constant difference.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def three (a b c : Row) : Side := a ::ₘ b ::ₘ c ::ₘ 0

structure ThreeData (p : ℕ) (a b c x y z : Row) : Prop where
  pos : 0<p
  rw : rowsOf p (three a b c)
  ru : rowsOf p (three x y z)
  ax : N a=N x
  by' : N b=N y
  cz : N c=N z
  agg : a+b+c=x+y+z
  sep : ∀ r∈three a b c, r∉three x y z

def shift (a x : Row) := (monicRow a).coeff 0 - (monicRow x).coeff 0

lemma shift_eq {a x : Row} (e : N a=N x) : monicRow a=monicRow x+C (shift a x) := by
  rw [shift,map_sub]
  unfold N at e
  linear_combination e

lemma shift_ne {a x : Row} (e : N a=N x) (ne : a≠x) : shift a x≠0 := by
  intro h
  have eq := shift_eq e
  rw [h,map_zero,add_zero] at eq
  exact ne (monicRow_injective eq)

lemma next_power {a x : Row} {p : ℕ} (pos : 0<p) (ha : a.card=p) (hx : x.card=p)
    (e : N a=N x) :
    form (reciprocalPower p) a-form (reciprocalPower p) x= -(p:ℚ)*shift a x := by
  have he := newton_first (L:=negativeRoots a) (M:=negativeRoots x) pos
    (fun j hj lt => by
      rw [neg_moment,neg_moment,N_powers (ha.trans hx.symm) e _ hj (lt.trans_eq ha.symm)])
  have last (c : Row) (hc : c.card=p) :
      (elementary (negativeRoots c)).coeff p=(monicRow c).coeff 0 := by
    have eq := reverse_coeff (negativeRoots c) p (by simp [negativeRoots,hc])
    rw [negative_product,show (negativeRoots c).card=p from (Multiset.card_map _ _).trans hc,
      Nat.sub_self] at eq
    exact eq.symm
  have sign : (-1:ℚ)^(p-1)*(-1:ℚ)^p= -1 := by
    rw [←pow_add,show p-1+p=2*(p-1)+1 by omega,pow_succ,pow_mul]
    norm_num
  rw [last a ha,last x hx,neg_moment,neg_moment,←mul_sub,←mul_assoc,sign] at he
  rw [shift]
  linear_combination he

lemma size_positive_diff {a c : Row} (ne : N a≠N c) :
    0<(monicRow a-monicRow c).natDegree := by
  by_contra! h
  have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [coeff_sub,map_sub] at e
  exact ne (by unfold N; linear_combination e)

lemma size_below_diff {a c : Row} {p : ℕ} (ha : a.card=p) (hc : c.card=p) (ne : N a≠N c) :
    (monicRow a-monicRow c).natDegree<p := by
  have hd := size_positive_diff ne
  have hu := sub_degree ((monicRow_degree a).trans ha).le ((monicRow_degree c).trans hc).le
  rcases eq_or_lt_of_le hu with he|he
  · have top (r : Row) (hr : r.card=p) : (monicRow r).coeff p=1 := by
      have h := (monicRow_monic r).coeff_natDegree
      rwa [monicRow_degree,hr] at h
    have hz : monicRow a-monicRow c≠0 := by
      intro h; rw [h,natDegree_zero] at hd; omega
    have := mem_support_iff.mp (natDegree_mem_support_of_ne_zero hz)
    rw [he,coeff_sub,top a ha,top c hc,sub_self] at this
    exact False.elim (this rfl)
  · exact he

lemma distinct_record {a b c x y z : Row} {p : ℕ} (pos : 0<p)
    (ha : a.card=p) (hb : b.card=p) (hz : z.card=p)
    (agg : a+b+c=x+y+z) (ax : N a=N x) (by' : N b=N y)
    (sep : ∀ i∈({a,b} : Side), ∀ j∈({x,y} : Side), i≠j) : N a≠N b := by
  intro same
  have h : a+b ≤ z := by
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases he : i ∈ a+b
    · obtain ⟨r,hr,hi⟩ : ∃ r ∈ ({a,b} : Side), i ∈ r := by
        rcases Multiset.mem_add.mp he with hm|hm
        · exact ⟨a,by simp,hm⟩
        · exact ⟨b,by simp,hm⟩
      have hh : N r=N a := by
        rcases (show r=a ∨ r=b by simpa using hr) with rfl|rfl
        · rfl
        · exact same.symm
      have hn : i∉x := fun h => sep r hr x (by simp) (shared_root (hh.trans ax) hi h)
      have hm : i∉y := fun h => sep r hr y (by simp)
        (shared_root (hh.trans (same.trans by')) hi h)
      have e := congrArg (Multiset.count i) agg
      rw [Multiset.count_add i (a+b) c,Multiset.count_add i (x+y) z,Multiset.count_add i x y,
        Multiset.count_eq_zero.mpr hn,Multiset.count_eq_zero.mpr hm] at e
      omega
    · rw [Multiset.count_eq_zero.mpr he]; exact Nat.zero_le _
  have le := Multiset.card_le_card h
  rw [Multiset.card_add,ha,hb,hz] at le
  omega

variable {a b c x y z : Row} {p : ℕ}

lemma ThreeData.different (e : ThreeData p a b c x y z) : N a≠N c ∧ N b≠N c := by
  have hx := e.ru x (by simp [three])
  have hy := e.ru y (by simp [three])
  have ha := e.rw a (by simp [three])
  have hb := e.rw b (by simp [three])
  have hc := e.rw c (by simp [three])
  constructor
  · refine distinct_record (c:=b) e.pos ha hc hy ?_ e.ax e.cz ?_
    · rw [add_right_comm a,add_right_comm x,e.agg]
    · intro i hi j hj he
      simp at hi hj
      exact e.sep i (by simp [three]; tauto) (by rw [he]; simp [three]; tauto)
  · refine distinct_record (c:=a) e.pos hb hc hx ?_ e.by' e.cz ?_
    · rw [add_comm _ a,←add_assoc,add_comm _ x,←add_assoc,e.agg]
    · intro i hi j hj he
      simp at hi hj
      exact e.sep i (by simp [three]; tauto) (by rw [he]; simp [three]; tauto)

end D7.RowRec
end

-- Original module D7.RowRecTriPencil
/-!
# Three rows: the pencil from reciprocal tests

Polarization with y_p gives all weighted lower moments. The product
identity comes from the given aggregate, and each of the three scalar
shifts is nonzero after cancellation.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def quadraticChange (W U : Side) (z : Vector) := rowMoment W z 2-rowMoment U z 2

def bilinearChange (W U : Side) (v z : Vector) := mixed W v z 1 1-mixed U v z 1 1

def restrictedZero (W U : Side) (p : ℕ) : Prop :=
  ∀ v∈tests (p+1), quadraticChange W U v=0

lemma form_add (v z : Vector) (c : Row) : form (v+z) c=form v c+form z c := by
  simp only [form,Pi.add_apply,Multiset.sum_map_add]

lemma polarize (W : Side) (v z : Vector) :
    rowMoment W (v+z) 2 = rowMoment W v 2 + rowMoment W z 2 + 2*mixed W v z 1 1 := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment,mixed]
  | cons c W ih =>
    rw [rowMoment_cons,rowMoment_cons,rowMoment_cons,ih,form_add]
    unfold mixed
    rw [Multiset.map_cons,Multiset.sum_cons]
    ring

lemma bilinear_identity (W U : Side) (v z : Vector) :
    2*bilinearChange W U v z =
      quadraticChange W U (v+z)-quadraticChange W U v-quadraticChange W U z := by
  unfold bilinearChange quadraticChange
  rw [polarize,polarize]
  ring

lemma restrictedZero.polar {W U : Side} {p : ℕ} (h : restrictedZero W U p)
    {v z : Vector} (hv : v∈tests (p+1)) (hz : z∈tests (p+1)) :
    bilinearChange W U v z=0 := by
  have e := bilinear_identity W U v z
  rw [h _ (Submodule.add_mem _ hv hz),h _ hv,h _ hz] at e
  linarith

lemma row_sum (z : Vector) (a b c : Row) :
    form z (a+b+c)=form z a+form z b+form z c := by simp [form]

lemma mixed_three (a b c : Row) (v z : Vector) :
    mixed (three a b c) v z 1 1=form v a*form z a+form v b*form z b+form v c*form z c := by
  simp [mixed,three,add_assoc]

variable {p : ℕ} {a b c x y z : Row}

lemma ThreeData.shifts (e : ThreeData p a b c x y z) :
    shift a x≠0 ∧ shift b y≠0 ∧ shift c z≠0 := by
  have sep {r s : Row} (hr : r∈three a b c) (hs : s∈three x y z) : r≠s :=
    fun he => e.sep r hr (he.symm ▸ hs)
  exact ⟨shift_ne e.ax (sep (by simp [three]) (by simp [three])),
    shift_ne e.by' (sep (by simp [three]) (by simp [three])),
    shift_ne e.cz (sep (by simp [three]) (by simp [three]))⟩

lemma ThreeData.last (e : ThreeData p a b c x y z) :
    form (reciprocalPower p) a-form (reciprocalPower p) x= -(p:ℚ)*shift a x ∧
    form (reciprocalPower p) b-form (reciprocalPower p) y= -(p:ℚ)*shift b y ∧
    form (reciprocalPower p) c-form (reciprocalPower p) z= -(p:ℚ)*shift c z := by
  exact ⟨next_power e.pos (e.rw a (by simp [three])) (e.ru x (by simp [three])) e.ax,
    next_power e.pos (e.rw b (by simp [three])) (e.ru y (by simp [three])) e.by',
    next_power e.pos (e.rw c (by simp [three])) (e.ru z (by simp [three])) e.cz⟩

lemma ThreeData.shift_sum (e : ThreeData p a b c x y z) :
    shift a x+shift b y+shift c z=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := e.last
  have h := congrArg (form (reciprocalPower p)) e.agg
  rw [row_sum,row_sum] at h
  apply mul_left_cancel₀ (show (p:ℚ)≠0 from Nat.cast_ne_zero.mpr e.pos.ne')
  linear_combination h₁+h₂+h₃-h

lemma ThreeData.matches (e : ThreeData p a b c x y z) {v : Vector} (hv : v∈tests p) :
    form v a=form v x ∧ form v b=form v y ∧ form v c=form v z := by
  exact ⟨N_test (e.rw _ (by simp [three])) (e.ru _ (by simp [three])) e.ax hv,
    N_test (e.rw _ (by simp [three])) (e.ru _ (by simp [three])) e.by' hv,
    N_test (e.rw _ (by simp [three])) (e.ru _ (by simp [three])) e.cz hv⟩

lemma ThreeData.weighted (e : ThreeData p a b c x y z)
    (vanish : restrictedZero (three a b c) (three x y z) p) (v : Vector) (hv : v∈tests p) :
    shift a x*form v a + shift b y*form v b + shift c z*form v c=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := e.last
  obtain ⟨e₁,e₂,e₃⟩ := e.matches hv
  have h := vanish.polar (test_power (Nat.lt_succ_self p)) (tests_mono (Nat.le_succ p) hv)
  rw [bilinearChange,mixed_three,mixed_three,←e₁,←e₂,←e₃] at h
  apply mul_left_cancel₀ (show (p:ℚ)≠0 from Nat.cast_ne_zero.mpr e.pos.ne')
  linear_combination form v a*h₁+form v b*h₂+form v c*h₃-h

theorem ThreeData.pencil (e : ThreeData p a b c x y z)
    (vanish : restrictedZero (three a b c) (three x y z) p) :
    Pencil (monicRow c) (monicRow x-monicRow c) (monicRow y-monicRow c)
      (shift a x) (shift b y) (shift c z) := by
  obtain ⟨ha,hb,hc⟩ := e.shifts
  have dx : N x≠N c := by rw [←e.ax]; exact e.different.1
  have dy : N y≠N c := by rw [←e.by']; exact e.different.2
  have c₀ := e.rw c (by simp [three])
  refine ⟨ha,hb,hc,e.shift_sum,(monicRow_monic c).ne_zero,
    size_positive_diff dx,size_positive_diff dy,?_,?_,?_,?_⟩
  · rw [monicRow_degree,c₀]; exact size_below_diff (e.ru x (by simp [three])) c₀ dx
  · rw [monicRow_degree,c₀]; exact size_below_diff (e.ru y (by simp [three])) c₀ dy
  · have prod := congrArg monicRow e.agg
    simp only [monicRow_add] at prod
    rw [add_sub_cancel,add_sub_cancel,←shift_eq e.ax,←shift_eq e.by',
      show monicRow c-C (shift c z)=monicRow z by linear_combination shift_eq e.cz]
    exact prod
  · rw [add_sub_cancel,add_sub_cancel,←shift_eq e.ax,←shift_eq e.by',monicRow_degree,c₀]
    exact log_bound (e.rw _ (by simp [three])) (e.rw _ (by simp [three])) c₀ _ _ _
      (fun k hk => e.weighted vanish _ (test_power hk))

end D7.RowRec
end

-- Original module D7.RowRecCutPower
/-!
# The first differing reciprocal direction

For two monic rows of degree p a difference of degree r means that
their power sums first change at p-r. The conversion includes the
power sum of order p and does not presuppose nonzero roots.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {a b : Row} {p d : ℕ}

lemma reversed_at (a : Row) (ha : a.card=p) (i : ℕ) (hi : i≤p) :
    (monicRow a).coeff (p-i)=(elementary (negativeRoots a)).coeff i := by
  have hc : (negativeRoots a).card=p := (Multiset.card_map _ _).trans ha
  have e := reverse_coeff (negativeRoots a) i (hi.trans hc.ge)
  rwa [negative_product,hc] at e

lemma reciprocal_before (ha : a.card=p) (hb : b.card=p)
    (bound : (monicRow a-monicRow b).natDegree+d≤p) :
    ∀ i, i<d → form (reciprocalPower i) a=form (reciprocalPower i) b := by
  have h : ∀ i, i<d → moment (negativeRoots a) i=moment (negativeRoots b) i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      rcases eq_zero_or_pos i with rfl|hi
      · rw [neg_moment,neg_moment,show reciprocalPower 0=(fun _ => 1) by
          funext k; simp [reciprocalPower],form_const,form_const,ha,hb]
      have he := newton_first (L:=negativeRoots a) (M:=negativeRoots b) hi
        (fun j _ hj => ih j hj (hj.trans lt))
      rw [←reversed_at _ ha i (by omega),←reversed_at _ hb i (by omega),←coeff_sub,
        coeff_eq_zero_of_natDegree_lt (by omega),mul_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  intro i hi
  have eq := h i hi
  rw [neg_moment,neg_moment] at eq
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) eq

lemma reciprocal_first (ha : a.card=p) (hb : b.card=p)
    (bound : (monicRow a-monicRow b).natDegree+d=p) (ne : monicRow a ≠ monicRow b) :
    form (reciprocalPower d) a≠form (reciprocalPower d) b := by
  intro same
  have h : ∀ i, 0 < i → i<d+1 → moment (negativeRoots a) i=moment (negativeRoots b) i := by
    intro i _ hi
    rw [neg_moment,neg_moment]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · rw [same]
    · rw [reciprocal_before ha hb bound.le i lt]
  have eq := newton_low h d (Nat.lt_succ_self _)
  rw [←reversed_at _ ha d (by omega),←reversed_at _ hb d (by omega),←sub_eq_zero,←coeff_sub,
    show p-d=(monicRow a-monicRow b).natDegree by omega] at eq
  exact mem_support_iff.mp (natDegree_mem_support_of_ne_zero (sub_ne_zero.mpr ne)) eq

lemma col_nonneg (a : Row) (i : ℕ) : 0≤col a i := Nat.cast_nonneg _

lemma same_sign_rows {x y : Row} {k : ℚ}
    (ha : a.card=p) (hb : b.card=p) (hk : 0≤k)
    (ax : ∀ i∈a, i∉x) (by' : ∀ i∈b, i∉y)
    (eq : ∀ i, col a i-col x i=k*(col b i-col y i)) : a=b := by
  rcases le_total k 1 with h|h
  · apply Multiset.eq_of_le_of_card_le _ (hb.trans ha.symm).le
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases hi : i∈a
    · have he := eq i
      rw [col_zero (ax i hi),sub_zero] at he
      apply (Nat.cast_le (α:=ℚ)).mp
      change col a i ≤ col b i
      rw [he]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (col_nonneg _ _)) hk).trans
        (mul_le_of_le_one_left (col_nonneg _ _) h)
    · rw [Multiset.count_eq_zero.mpr hi]
      exact Nat.zero_le _
  · symm
    apply Multiset.eq_of_le_of_card_le _ (ha.trans hb.symm).le
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases hi : i∈b
    · have he := eq i
      rw [col_zero (by' i hi),sub_zero] at he
      apply (Nat.cast_le (α:=ℚ)).mp
      change col b i ≤ col a i
      exact (le_mul_of_one_le_left (col_nonneg _ _) h).trans
        (he.symm.le.trans (sub_le_self _ (col_nonneg _ _)))
    · rw [Multiset.count_eq_zero.mpr hi]
      exact Nat.zero_le _

lemma proportional_rows {x y : Row} {u v : ℚ}
    (ha : a.card=p) (hb : b.card=p) (hy : y.card=p) (hu : u≠0)
    (ax : ∀ i∈a, i∉x) (by' : ∀ i∈b, i∉y)
    (eq : ∀ i, u*(col a i-col x i)+v*(col b i-col y i)=0) : a=b ∨ a=y := by
  let k := -v/u
  have h (i : ℕ) : col a i-col x i=k*(col b i-col y i) := by
    unfold k
    field_simp
    linear_combination eq i
  rcases le_total 0 k with hk|hk
  · exact Or.inl (same_sign_rows ha hb hk ax by' h)
  · right
    apply same_sign_rows ha hy (neg_nonneg.mpr hk) ax
      (fun i hi h' => by' i h' hi)
    intro i
    rw [h]
    ring

end D7.RowRec
end

-- Original module D7.RowRecThreeRows
/-!
# Detection of a nonzero three-row change

If the quadratic form vanishes even on the p-th reciprocal direction
and its predecessors, it is first detected by polarization at p/2.
The hypotheses here concern only actual rows and their aggregate and
monic records.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def detectedAt (W U : Side) (d : ℕ) : Prop :=
  (∀ i, i<d → ∀ v, bilinearChange W U (reciprocalPower i) v=0) ∧
    ∃ v, bilinearChange W U (reciprocalPower d) v≠0

def halfDetected (W U : Side) (p : ℕ) : Prop :=
  ∃ d, 0<d ∧ 2*d=p ∧ detectedAt W U d

variable {p : ℕ} {a b c x y z : Row}

lemma ThreeData.bilinear (e : ThreeData p a b c x y z) {v : Vector} (hv : v∈tests p)
    (w : Vector) :
    bilinearChange (three a b c) (three x y z) v w =
      (form v a-form v c)*(form w a-form w x)+(form v b-form v c)*(form w b-form w y) := by
  obtain ⟨ha,hb,hc⟩ := e.matches hv
  have h := congrArg (form w) e.agg
  rw [row_sum,row_sum] at h
  rw [bilinearChange,mixed_three,mixed_three,←ha,←hb,←hc]
  linear_combination form v c*h

lemma ThreeData.detect (e : ThreeData p a b c x y z) {v : Vector} (hv : v∈tests p)
    (diff : form v a≠form v c) :
    ∃ w, bilinearChange (three a b c) (three x y z) v w≠0 := by
  by_contra! bad
  have ha := e.rw a (by simp [three])
  have hb := e.rw b (by simp [three])
  have hy := e.ru y (by simp [three])
  have hn {r t : Row} (hr : r∈three a b c) (ht : t∈three x y z) (h : N r=N t) :
      ∀ i∈r, i∉t :=
    fun i hi hj => e.sep r hr ((shared_root h hi hj).symm ▸ ht)
  have ne : N a≠N b := by
    apply distinct_record e.pos ha hb (e.ru z (by simp [three])) e.agg e.ax e.by'
    intro i hi j hj h
    simp at hi hj
    exact e.sep i (by simp [three]; tauto) (by rw [h]; simp [three]; tauto)
  have h (i : ℕ) := bad (coordinate i)
  simp only [e.bilinear hv,col_form] at h
  have he := proportional_rows ha hb hy (sub_ne_zero.mpr diff)
    (hn (by simp [three]) (by simp [three]) e.ax)
    (hn (by simp [three]) (by simp [three]) e.by') h
  rcases he with he|he
  · exact ne (congrArg N he)
  · exact e.sep a (by simp [three]) (by rw [he]; simp [three])

theorem ThreeData.half (e : ThreeData p a b c x y z)
    (vanish : restrictedZero (three a b c) (three x y z) p) :
    halfDetected (three a b c) (three x y z) p := by
  have t := e.pencil vanish
  let d := (monicRow x-monicRow c).natDegree
  have eq : 2*d=p := t.half.trans ((monicRow_degree c).trans (e.rw _ (by simp [three])))
  have pos : 0<d := t.rpos
  have second : (monicRow y-monicRow c).natDegree=d := t.equal_degree.symm
  have hx := e.ru x (by simp [three])
  have hy := e.ru y (by simp [three])
  have hc := e.rw c (by simp [three])
  have left : (monicRow x-monicRow c).natDegree+d=p := by change d+d=p; omega
  refine ⟨d,pos,eq,?_,?_⟩
  · intro i hi v
    have hz : reciprocalPower i∈tests p := test_power (by omega)
    obtain ⟨h₁,h₂,_⟩ := e.matches hz
    rw [e.bilinear hz,h₁,h₂,reciprocal_before hx hc left.le i hi,
      reciprocal_before hy hc (d:=d) (by omega) i hi,sub_self,zero_mul,zero_mul,zero_add]
  · have hz : reciprocalPower d∈tests p := test_power (by omega)
    apply e.detect hz
    rw [(e.matches hz).1]
    exact reciprocal_first hx hc left (sub_ne_zero.mp t.r_ne)

variable {W U : Side}

lemma match_three (same : (three a b c).map N=U.map N) :
    ∃ x y z, U=three x y z ∧ N a=N x ∧ N b=N y ∧ N c=N z := by
  obtain ⟨x,P,rfl,ax,hP⟩ := extract_record same
  obtain ⟨y,Q,rfl,by',hQ⟩ := extract_record hP
  obtain ⟨z,R,rfl,cz,hR⟩ := extract_record hQ
  have h := map_card hR
  rw [Multiset.card_zero] at h
  rw [Multiset.card_eq_zero.mp h.symm]
  exact ⟨x,y,z,rfl,ax,by',cz⟩

lemma first_aggregate (same : W.sum=U.sum) : Below W U 2 := by
  intro z j hj lt
  rw [show j=1 by omega,rowMoment,rowMoment,←form_sum,←form_sum,same]

lemma three_separate (hp : 0<p) (sw : rowsOf p W) (same : W.map N=U.map N)
    (card : W.card=3) (agg : W.sum=U.sum) (ne : W≠U) :
    ∀ r∈W, r∉U := by
  intro r hr hu
  obtain ⟨P,rfl⟩ := Multiset.exists_cons_of_mem hr
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hu
  rw [Multiset.map_cons,Multiset.map_cons,Multiset.cons_inj_right] at same
  rw [Multiset.sum_cons,Multiset.sum_cons,add_left_cancel_iff] at agg
  rw [Multiset.card_cons] at card
  have he := few_rows (by decide : 2≤2) hp
    (fun c hc => sw c (Multiset.mem_cons.mpr (Or.inr hc)))
    same (first_aggregate agg) (Or.inl (by omega))
  exact ne (by rw [he])

theorem three_rows (hp : 0<p) (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.map N=U.map N) (card : W.card=3) (agg : W.sum=U.sum)
    (ne : W≠U) (vanish : restrictedZero W U p) : halfDetected W U p := by
  have sep := three_separate hp sw same card agg ne
  obtain ⟨a,b,c,h⟩ := Multiset.card_eq_three.mp card
  change W=three a b c at h
  subst W
  obtain ⟨x,y,z,rfl,ax,by',cz⟩ := match_three same
  apply ThreeData.half _ vanish
  exact ⟨hp,sw,su,ax,by',cz,by simpa [three,add_assoc] using agg,sep⟩

end D7.RowRec
end
