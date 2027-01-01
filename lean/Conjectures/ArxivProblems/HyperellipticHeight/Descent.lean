import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.PointEstimate

/-!
# Descent and rationality

Compare specializations along rows and columns on the branch grid.
Descend to an odd exponent over the algebraic closure. A nonsplit
branch would then force an odd order of vanishing of a square.
-/

/-! Branch lines as polynomial specializations. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

def line (x : K) : K[X][Y] →+* K[X] := mapRingHom (evalRingHom x)

lemma line_C (x : K) (F : K[X]) : line x (C F) = C (F.eval x) := by
  change (C F).map (evalRingHom x) = _
  rw [Polynomial.map_C,coe_evalRingHom]

lemma line_swap (x : K) (F : K[X]) : line x (swap (C F)) = F := by
  have he : (evalRingHom x).comp C = RingHom.id K := by
    ext
    exact eval_C
  rw [swap_C]
  change (F.map C).map _ = _
  rw [Polynomial.map_map,he,Polynomial.map_id]

lemma line_eval (A : K[X][Y]) (x y : K) :
    (line x A).eval y = A.evalEval x y := map_evalRingHom_eval _ _ _

lemma line_cross (q : ℕ) (x : K) :
    line x (cross K q) = (X-C (x^q))*(X^q-C x) := by
  have e : line x Y = X := Polynomial.map_X _
  rw [cross,axis,map_mul,map_sub,e,line_C,eval_X_pow,map_neg,map_sub,swap_Y,
    map_sub,line_C,line_swap,eval_X,neg_sub]

lemma line_square {x : K} (hx : F.eval x = 0)
    (he : A^2-grid F G*B^2=cross K q ^ v) :
    (line x A)^2 = (line x (cross K q))^v := by
  have hh := congrArg (line x) he
  rw [map_sub,map_mul,grid,map_mul,line_C,hx,map_zero,zero_mul,zero_mul,
    sub_zero,map_pow,map_pow] at hh
  exact hh

lemma flip_equation (he : A^2-grid F G*B^2=cross K q ^ v) :
    (swap A)^2-grid G F*(swap B)^2=cross K q ^ v := by
  have hh := congrArg swap he
  have ht : swap (cross K q) = cross K q := turn_cross true
  rwa [map_sub,map_mul,map_pow,map_pow,map_pow,ht,swap_grid] at hh

lemma dvd_from_lines (hf : F.Separable) (hs : F.Splits)
    (hz : ∀ x : K, F.eval x = 0 → line x A = 0) : C F ∣ A := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  by_cases hn : A.coeff i=0
  · rw [hn];exact dvd_zero _
  refine hs.dvd_of_roots_le_roots hf.ne_zero ((Multiset.le_iff_subset (nodup_roots hf)).mpr ?_)
  intro x hx
  have he := congrArg (fun P : K[X] => P.coeff i)
    (hz x ((mem_roots hf.ne_zero).mp hx))
  exact (mem_roots hn).mpr (by
    simpa only [IsRoot.def,line,coe_mapRingHom,coeff_map,coe_evalRingHom,coeff_zero] using he)
end PaleyWeil

end

/-! Connectivity after deleting two possible neighbors per branch line. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

/-- At most two incident edges of the complete grid are deleted per
row. Thus any two rows have a common surviving column. -/
lemma common_neighbor [IsAlgClosed K]
    (hq : 0 < q) (hi : Function.Injective (fun x : K => x^q))
    (hg : G.Separable) (hs : 5 ≤ G.natDegree) (x z : K) :
    ∃ y, G.eval y = 0 ∧ (cross K q).evalEval x y ≠ 0 ∧ (cross K q).evalEval z y ≠ 0 := by
  classical
  obtain ⟨s,hs'⟩ := IsAlgClosed.exists_pow_nat_eq x hq
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq z hq
  let E := ({x^q,s,z^q,t} : Finset K)
  have hE : E.card ≤ 4 := by
    unfold E
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ (card_singleton _).le)))))
  have hn : ¬ G.roots.toFinset ⊆ E := by
    intro hh
    have he := (card_le_card hh).trans hE
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hg),
      ← (IsAlgClosed.splits G).natDegree_eq_card_roots] at he
    omega
  obtain ⟨y,hy,he⟩ := not_subset.mp hn
  have h := (mem_roots hg.ne_zero).mp (Multiset.mem_toFinset.mp hy)
  simp only [E,mem_insert,mem_singleton,not_or] at he
  have h₁ : y^q ≠ x := by rw [← hs'];exact mt (@hi y s) he.2.1
  have h₂ : y^q ≠ z := by rw [← ht];exact mt (@hi y t) he.2.2.2
  refine ⟨y,h,?_,?_⟩
  · rw [← line_eval,line_cross,eval_mul,eval_sub,eval_sub,eval_C,eval_C,eval_X,eval_X_pow]
    exact mul_ne_zero (sub_ne_zero.mpr he.1) (sub_ne_zero.mpr h₁)
  rw [← line_eval,line_cross,eval_mul,eval_sub,eval_sub,eval_C,eval_C,eval_X,eval_X_pow]
  exact mul_ne_zero (sub_ne_zero.mpr he.2.2.1) (sub_ne_zero.mpr h₂)
end PaleyWeil

end

/-! A single sign determines all branch restrictions, even outside the field of definition. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

lemma agree_at {x y : K} (ho : ringChar K ≠ 2)
    (hx : F.eval x = 0) (hm : (cross K q).evalEval x y ≠ 0)
    (he : A^2-grid F G*B^2=cross K q ^ (2*w)) :
    line x A = (line x (cross K q))^w ↔
      A.evalEval x y = (cross K q).evalEval x y ^ w := by
  constructor
  · intro h
    rw [← line_eval,← line_eval,h,eval_pow]
  intro h
  have hz := line_square hx he
  rw [mul_comm 2 w,pow_mul] at hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with ha|ha
  · exact ha
  have hh := congrArg (fun P : K[X] => P.eval y) ha
  change (line x A).eval y = (-(line x (cross K q))^w).eval y at hh
  rw [eval_neg,eval_pow,line_eval,line_eval,h] at hh
  exact (pow_ne_zero w hm ((Ring.eq_self_iff_eq_zero_of_char_ne_two ho).mp hh.symm)).elim

lemma agreement {x y : K} (ho : ringChar K ≠ 2)
    (hx : F.eval x = 0) (hy : G.eval y = 0) (hm : (cross K q).evalEval x y ≠ 0)
    (he : A^2-grid F G*B^2=cross K q ^ (2*w)) :
    line x A = (line x (cross K q))^w ↔
      line y (swap A) = (line y (cross K q))^w := by
  have eq : (cross K q).evalEval y x = (cross K q).evalEval x y := by
    have h := eval_flip (cross K q) y x
    rwa [show swap (cross K q)=cross K q from turn_cross true] at h
  rw [agree_at ho hx hm he,agree_at ho hy (show (cross K q).evalEval y x ≠ 0 by rwa [eq])
      (flip_equation he),eq,eval_flip]

lemma cross_flip (q : ℕ) (x y : K) :
    (cross K q).evalEval y x = (cross K q).evalEval x y := by
  have h := eval_flip (cross K q) y x
  rwa [show swap (cross K q) = cross K q from turn_cross true] at h

lemma grid_sign [IsAlgClosed K] (ho : ringChar K ≠ 2)
    (hq : 0 < q) (hi : Function.Injective (fun x : K => x^q))
    (hf : F.Separable) (hg : G.Separable) (hs : 5 ≤ F.natDegree) (ht : 5 ≤ G.natDegree)
    (he : A^2-grid F G*B^2=cross K q ^ (2*w))
    {x : K} (hx : F.eval x = 0) (ha : line x A = (line x (cross K q))^w) :
    grid F G ∣ A-cross K q ^ w := by
  have all (z : K) (hz : F.eval z=0) : line z A = (line z (cross K q))^w := by
    obtain ⟨y,hy,hyx,hyz⟩ := common_neighbor hq hi hg ht x z
    exact (agreement ho hz hy hyz he).mpr ((agreement ho hx hy hyx he).mp ha)
  apply (grid_rel hf.ne_zero hg.ne_zero).mul_dvd
  · apply dvd_from_lines hf (IsAlgClosed.splits F)
    intro z hz
    rw [map_sub,map_pow,all z hz,sub_self]
  suffices hd : C G ∣ swap (A-cross K q ^ w) from swapped_dvd hd
  rw [map_sub,map_pow,show swap (cross K q) = cross K q from turn_cross true]
  apply dvd_from_lines hg (IsAlgClosed.splits G)
  intro y hy
  obtain ⟨z,hz,hm,_⟩ := common_neighbor hq hi hf hs y y
  rw [cross_flip] at hm
  rw [map_sub,map_pow,(agreement ho hz hy hm he).mp (all z hz),sub_self]
end PaleyWeil

end

/-! Halving to odd order over an algebraic closure. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

lemma CrossNorm.halve [IsAlgClosed K] (ho : ringChar K ≠ 2)
    (hq : 1 < q) (hi : Function.Injective (fun x : K => x^q))
    (hf : F.Separable) (hg : G.Separable) (hs : 5 ≤ F.natDegree) (ht : 5 ≤ G.natDegree)
    (hw : 0 < w) (H : CrossNorm q (2*w) F G) :
    CrossNorm q w F G := by
  obtain ⟨A,B,ha,he⟩ := H
  have hQ := lt_trans Nat.zero_lt_one hq
  have hu := (grid_free hf.squarefree hg.squarefree).ne_zero
  have h2 : IsUnit (2:K[X][Y]) := by
    simpa only [map_ofNat] using (((isUnit_iff_ne_zero.mpr (Ring.two_ne_zero ho)).map
      (C : K →+* K[X])).map (C : K[X] →+* K[X][Y]))
  obtain ⟨x,hx,_⟩ := common_neighbor hQ hi hf hs 0 0
  have hz := line_square hx he
  rw [mul_comm 2 w,pow_mul] at hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h|h
  · exact half_equation hq h2 hw hu ha he (grid_sign ho hQ hi hf hg hs ht he hx h)
  have hA : Away q (-A) := fun i => by rw [map_neg];exact neg_ne_zero.mpr (ha i)
  have he' : (-A)^2-grid F G*B^2=cross K q ^ (2*w) := by rwa [show (-A)^2=A^2 by ring]
  have hs' : line x (-A) = (line x (cross K q))^w := by rw [map_neg,h,neg_neg]
  exact half_equation hq h2 hw hu hA he' (grid_sign ho hQ hi hf hg hs ht he' hx hs')

lemma descend [IsAlgClosed K] (ho : ringChar K ≠ 2)
    (hq : 1 < q) (hi : Function.Injective (fun x : K => x^q))
    (hf : F.Separable) (hg : G.Separable) (hs : 5 ≤ F.natDegree) (ht : 5 ≤ G.natDegree)
    (he : ∃ v, 0 < v ∧ CrossNorm q v F G) :
    ∃ v, Odd v ∧ CrossNorm q v F G := by
  classical
  obtain ⟨hv,H⟩ := Nat.find_spec he
  refine ⟨Nat.find he,?_,H⟩
  by_contra hn
  have hu := Nat.not_odd_iff_even.mp hn
  obtain ⟨w,hw⟩ := hu
  rw [← two_mul] at hw
  rw [hw] at H
  have hp : 0 < w := by omega
  exact Nat.find_min he (show w < Nat.find he by omega)
    ⟨hp,H.halve ho hq hi hf hg hs ht hp⟩
end PaleyWeil

end

/-! An odd graph order forces every geometric branch to be rational. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

lemma root_of_odd {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P : R} (hv : Odd v) (hs : IsSquare (P^v)) : IsSquare P := by
  by_cases h : P=0
  · rw [h];exact IsSquare.zero
  obtain ⟨m,hm⟩ := hv
  rw [hm,pow_succ',mul_comm 2 m,pow_mul] at hs
  exact IsSquare.of_mul_right (pow_ne_zero _ (pow_ne_zero m h)) hs (IsSquare.sq _)

lemma linear_square {x : K} (h : IsSquare ((X-C x)*G)) : G.eval x = 0 := by
  obtain ⟨D,hd⟩ := h
  have he := congrArg (fun P : K[X] => P.eval x) hd
  have hz : D.eval x = 0 := by
    change ((X-C x)*G).eval x = (D*D).eval x at he
    rw [eval_mul,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at he
    exact mul_self_eq_zero.mp he.symm
  obtain ⟨T,ht⟩ := dvd_iff_isRoot.mpr (show D.IsRoot x from hz)
  rw [ht,mul_assoc] at hd
  have hh := mul_left_cancel₀ (X_sub_C_ne_zero x) hd
  rw [hh,eval_mul,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,mul_zero]

lemma rational_line (hv : Odd v) {x : K} (hx : F.eval x=0)
    (he : A^2-grid F G*B^2=cross K q ^ v) :
    (x^q)^q=x := by
  have hs := line_square hx he
  rw [line_cross] at hs
  have hh := root_of_odd hv (hs ▸ IsSquare.sq (line x A) :
    IsSquare (((X - C (x ^ q)) * (X ^ q - C x)) ^ v))
  have hz := linear_square hh
  rwa [eval_sub,eval_X_pow,eval_C,sub_eq_zero] at hz
end PaleyWeil

end

/-! An odd vertical degree fixes the sign of the leading term. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

lemma cross_monic (K : Type*) [Field K] (hq : 0 < q) : (cross K q).Monic := by
  have he : -swap (axis K q) = Y^q - C X := by
    rw [axis,map_sub,swap_Y,C_pow,map_pow,swap_X,neg_sub]
  rw [cross,he]
  apply Monic.mul
  · exact monic_X_sub_C (X^q)
  exact monic_X_pow_sub_C (X : K[X]) hq.ne'

lemma grid_degree (hf : F ≠ 0) (hg : G ≠ 0) : (grid F G).natDegree = G.natDegree := by
  rw [grid,natDegree_mul (C_ne_zero.mpr hf)
    ((map_ne_zero_iff _ swap.injective).mpr (C_ne_zero.mpr hg)),
    natDegree_C,swap_C,natDegree_map_eq_of_injective C_injective,zero_add]

lemma lower_second (hq : 0 < q) (hd : q+1=2*d)
    (hf : F ≠ 0) (hg : G ≠ 0) (ho : Odd G.natDegree)
    (he : A^2-grid F G*B^2=cross K q ^ v) :
    (grid F G*B^2).degree < (cross K q ^ v).degree := by
  by_cases hz : B = 0
  · rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (pow_ne_zero v (cross_ne _ _)))
  have hh : grid F G ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hf) ((map_ne_zero_iff _ swap.injective).mpr (C_ne_zero.mpr hg))
  have hm : (grid F G*B^2).natDegree = G.natDegree + 2*B.natDegree := by
    rw [natDegree_mul hh (pow_ne_zero _ hz),grid_degree hf hg,natDegree_pow]
  have hc : (cross K q ^ v).natDegree=2*(d*v) := by
    rw [natDegree_pow,(cross_degree K hq).1,hd]
    ring
  obtain ⟨m,hm'⟩ := ho
  apply degree_lt_degree
  by_contra hn
  have hlt : (cross K q ^ v).natDegree < (grid F G*B^2).natDegree := by omega
  have ht := congrArg natDegree (sub_eq_iff_eq_add.mp he)
  rw [natDegree_pow,natDegree_add_eq_right_of_natDegree_lt hlt] at ht
  omega

lemma leading_sign (hq : 0 < q) (hd : q+1=2*d)
    (hf : F ≠ 0) (hg : G ≠ 0) (ho : Odd G.natDegree)
    (he : A^2-grid F G*B^2=cross K q ^ v) :
    ∃ c : K, c^2=1 ∧ A.coeff (d*v) = C c := by
  have hl := lower_second hq hd hf hg ho he
  have hc : (A^2).leadingCoeff = 1 := by
    rw [sub_eq_iff_eq_add.mp he,leadingCoeff_add_of_degree_lt' hl,
      ((cross_monic K hq).pow v).leadingCoeff]
  have ht : A.natDegree = d*v := by
    have hm := congrArg natDegree (sub_eq_iff_eq_add.mp he)
    rw [natDegree_pow,natDegree_add_eq_left_of_degree_lt hl,natDegree_pow,
      (cross_degree K hq).1,hd] at hm
    nlinarith
  rw [← ht,coeff_natDegree]
  rw [leadingCoeff_pow,sq_eq_one_iff] at hc
  rcases hc with h|h
  · exact ⟨1,by simp,by rw [h,map_one]⟩
  exact ⟨-1,by simp,by rw [h,map_neg,map_one]⟩
end PaleyWeil

end

/-! The two independent leading signs control every finite difference. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

lemma line_lc (c x : K) {n : ℕ} (he : A.coeff n=C c) :
    (line x A).coeff n = c := by
  change (A.map (evalRingHom x)).coeff n=c
  rw [coeff_map,he,coe_evalRingHom,eval_C]

lemma square_sign {P Q : K[X]} {c : K} {m : ℕ}
    (hc : P.coeff m = c) (hq : Q.coeff m = 1) (hs : P^2=Q^2) :
    P = C c*Q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rw [h,hq] at hc
    rw [← hc,map_one,one_mul,h]
  rw [h,coeff_neg,hq] at hc
  rw [← hc,map_neg,map_one,neg_one_mul,h]

lemma fixed_line (hd : q+1=2*d)
    (hpow : ∀ y : K, (X-C y)^q=X^q-C (y^q))
    (hv : Odd v) {x c : K} (hx : F.eval x=0)
    (he : A^2-grid F G*B^2=cross K q ^ v)
    (hc : A.coeff (d*v) = C c) :
    line x A = C c * (X-C (x^q))^(d*v) := by
  have hm := (monic_X_sub_C (x^q)).pow (d*v)
  apply square_sign (line_lc c x hc)
  · have h := hm.coeff_natDegree
    rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at h
  rw [line_square hx he,line_cross]
  have hz := hpow (x^q)
  rw [rational_line hv hx he] at hz
  rw [← hz,← pow_succ',hd,← pow_mul,← pow_mul]
  congr 1
  ring

lemma fixed_signs (hq : 0 < q) (hd : q+1=2*d)
    (hpow : ∀ y : K, (X-C y)^q=X^q-C (y^q))
    (hf : F ≠ 0) (hg : G ≠ 0) (ho : Odd F.natDegree) (ho' : Odd G.natDegree)
    (hv : Odd v) (he : A^2-grid F G*B^2=cross K q ^ v) :
    ∃ c e : K, c^2=1 ∧ e^2=1 ∧
      ∀ x y, F.eval x=0 → G.eval y=0 →
        c*(y-x^q)^(d*v)=e*(x-y^q)^(d*v) := by
  have ht := flip_equation he
  obtain ⟨c,hc,hA⟩ := leading_sign hq hd hf hg ho' he
  obtain ⟨e,he',hB⟩ := leading_sign hq hd hg hf ho ht
  refine ⟨c,e,hc,he',?_⟩
  intro x y hx hy
  have h := (eval_flip A y x).symm
  rwa [← line_eval,← line_eval,fixed_line hd hpow hv hx he hA,
    fixed_line hd hpow hv hy ht hB,eval_mul,eval_mul,eval_pow,eval_pow,
    eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C,eval_C,eval_C] at h
end PaleyWeil

end
