import Conjectures.Langlands.FeiginFrenkelCriticalCenterAndOperIsomorphism.Vacuum
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/- An oscillator representation for detecting PBW symbols. -/

noncomputable section
namespace Fock
open MvPolynomial
open CriticalFields hiding map_sum

abbrev Poly (I : Type) := MvPolynomial (I × ℤ) ℂ
variable {I : Type} [DecidableEq I]

def Xop (a : I) (i : ℤ) : Module.End ℂ (Poly I) :=
  if i < 0 then LinearMap.mul ℂ (Poly I) (X (a,i)) else -(pderiv (a,i)).toLinearMap

def Yop (a : I) (j : ℤ) : Module.End ℂ (Poly I) :=
  if j < 0 then LinearMap.mul ℂ (Poly I) (X (a,-1-j)) else (pderiv (a,-1-j)).toLinearMap

omit [DecidableEq I] in
theorem Xneg (a : I) {i : ℤ} (h : i < 0) (v : Poly I) :
    Xop a i v = X (a,i) * v := by rw [Xop,ite_eq_left h]; rfl
omit [DecidableEq I] in
theorem Yneg (a : I) {i : ℤ} (h : i < 0) (v : Poly I) :
    Yop a i v = X (a,-1-i) * v := by rw [Yop,ite_eq_left h]; rfl
omit [DecidableEq I] in
theorem Xpos (a : I) {i : ℤ} (h : 0 ≤ i) (v : Poly I) :
    Xop a i v = -pderiv (a,i) v := by rw [Xop,ite_eq_right (not_lt.mpr h)]; rfl
omit [DecidableEq I] in
theorem Ypos (a : I) {i : ℤ} (h : 0 ≤ i) (v : Poly I) :
    Yop a i v = pderiv (a,-1-i) v := by rw [Yop,ite_eq_right (not_lt.mpr h)]; rfl

omit [DecidableEq I] in
theorem tx (a : I) : trunc (Xop a) := by
  intro v
  refine ⟨((v.vars.sup (fun p => p.2.toNat) : ℕ) : ℤ) + 1, fun i hi => ?_⟩
  rw [Xpos a (by omega),pderiv_eq_zero_of_notMem_vars,neg_zero]
  intro h
  have le : i.toNat ≤ v.vars.sup (fun p => p.2.toNat) :=
    Finset.le_sup (f := fun p => p.2.toNat) h
  omega

omit [DecidableEq I] in
theorem ty (a : I) : trunc (Yop a) := by
  intro v
  refine ⟨((v.vars.sup (fun p => (-p.2).toNat) : ℕ) : ℤ) + 1, fun i hi => ?_⟩
  rw [Ypos a (by omega),pderiv_eq_zero_of_notMem_vars]
  intro h
  have le : (-(-1-i)).toNat ≤ v.vars.sup (fun p => (-p.2).toNat) :=
    Finset.le_sup (f := fun p => (-p.2).toNat) h
  omega

omit [DecidableEq I] in
theorem xx (a b : I) (i j : ℤ) (v : Poly I) :
    Xop a i (Xop b j v) = Xop b j (Xop a i v) := by
  by_cases h : i < 0 <;> by_cases k : j < 0
  · rw [Xneg _ h,Xneg _ k,Xneg _ h,Xneg _ k,mul_left_comm]
  · simp only [Xneg _ h,Xpos _ (le_of_not_gt k),pderiv_mul,
      pderiv_X_of_ne (show (a,i) ≠ (b,j) from fun e => by have := congrArg Prod.snd e; simp at this; omega),
      zero_mul,zero_add,mul_neg]
  · simp only [Xneg _ k,Xpos _ (le_of_not_gt h),pderiv_mul,
      pderiv_X_of_ne (show (b,j) ≠ (a,i) from fun e => by have := congrArg Prod.snd e; simp at this; omega),
      zero_mul,zero_add,mul_neg]
  · simp only [Xpos _ (le_of_not_gt h),Xpos _ (le_of_not_gt k),map_neg,neg_neg]
    exact pderiv_comm _ _ _

omit [DecidableEq I] in
theorem yy (a b : I) (i j : ℤ) (v : Poly I) :
    Yop a i (Yop b j v) = Yop b j (Yop a i v) := by
  by_cases h : i < 0 <;> by_cases k : j < 0
  · rw [Yneg _ h,Yneg _ k,Yneg _ h,Yneg _ k,mul_left_comm]
  · simp only [Yneg _ h,Ypos _ (le_of_not_gt k),pderiv_mul,
      pderiv_X_of_ne (show (a,-1-i) ≠ (b,-1-j) from fun e => by have := congrArg Prod.snd e; simp at this; omega),
      zero_mul,zero_add]
  · simp only [Yneg _ k,Ypos _ (le_of_not_gt h),pderiv_mul,
      pderiv_X_of_ne (show (b,-1-j) ≠ (a,-1-i) from fun e => by have := congrArg Prod.snd e; simp at this; omega),
      zero_mul,zero_add]
  · simp only [Ypos _ (le_of_not_gt h),Ypos _ (le_of_not_gt k)]
    exact pderiv_comm _ _ _

theorem yx (a b : I) (i j : ℤ) (v : Poly I) :
    Yop a i (Xop b j v) = Xop b j (Yop a i v) + if b = a ∧ i+j = -1 then v else 0 := by
  by_cases h : i < 0 <;> by_cases k : j < 0
  · simp only [Yneg _ h,Xneg _ k,show i+j ≠ -1 by omega,and_false,↓reduceIte,add_zero]
    exact mul_left_comm _ _ _
  · rw [Yneg _ h,Xpos _ (le_of_not_gt k),Xpos _ (le_of_not_gt k),Yneg _ h,pderiv_mul]
    by_cases e : b = a ∧ i+j = -1
    · rw [ite_eq_left e,show (b,j) = (a,-1-i) from Prod.ext e.1 (by dsimp; omega),
        pderiv_X_self,one_mul,mul_neg]; abel
    rw [ite_eq_right e,pderiv_X_of_ne (show (a,-1-i) ≠ (b,j) by
      intro t; obtain ⟨u,l⟩ := Prod.mk.inj t; exact e ⟨u.symm,by omega⟩),zero_mul,zero_add,add_zero,mul_neg]
  · rw [Ypos _ (le_of_not_gt h),Xneg _ k,Xneg _ k,Ypos _ (le_of_not_gt h),pderiv_mul]
    by_cases e : b = a ∧ i+j = -1
    · rw [ite_eq_left e,show (b,j) = (a,-1-i) from Prod.ext e.1 (by dsimp; omega),
        pderiv_X_self,one_mul,add_comm]
    rw [ite_eq_right e,pderiv_X_of_ne (show (b,j) ≠ (a,-1-i) by
      intro t; obtain ⟨u,l⟩ := Prod.mk.inj t; exact e ⟨u,by omega⟩),zero_mul,zero_add,add_zero]
  · simp only [Ypos _ (le_of_not_gt h),Xpos _ (le_of_not_gt k),map_neg,
      show i+j ≠ -1 by omega,and_false,↓reduceIte,add_zero]
    rw [pderiv_comm]

def J (a b : I) : Ops (Poly I) := normal (tx a) (ty b) 0

omit [DecidableEq I] in
theorem vac (a b : I) (i : ℤ) (hi : 0 ≤ i) : J a b i 1 = 0 := by
  rw [J,normal_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro s
  by_cases h : s < 0
  · rw [pair_left h,Ypos _ (by omega),pderiv_one,map_zero]
  rw [pair_right (le_of_not_gt h),Xpos _ (by omega),pderiv_one,neg_zero,map_zero]

end Fock
end

noncomputable section
namespace Fock
open CriticalFields
open Function
variable {I : Type} [DecidableEq I]
variable (a b c d : I) (i j s : ℤ) (v : Poly I)

theorem px :
    pair (Xop a) (Yop b) 0 i s (Xop c j v) - Xop c j (pair (Xop a) (Yop b) 0 i s v) =
    if s = i+j then (if c = b then Xop a (i+j) v else 0) else 0 := by
  have e : i-1-s+j = -1 ↔ s = i+j := by omega
  by_cases h : s < 0
  · rw [pair_left h,pair_left h,yx,xx c a,map_add]
    simp only [e]; by_cases t : s = i+j <;> by_cases u : c = b <;> simp [t,u]
  rw [pair_right (le_of_not_gt h),pair_right (le_of_not_gt h),xx a c,yx]
  simp only [e]; by_cases t : s = i+j <;> by_cases u : c = b <;> simp [t,u]

theorem py' :
    Yop c j (pair (Xop a) (Yop b) 0 i s v) - pair (Xop a) (Yop b) 0 i s (Yop c j v) =
    if s = -1-j then (if a = c then Yop b (i+j) v else 0) else 0 := by
  have e : j+s = -1 ↔ s = -1-j := by omega
  have eq : s = -1-j → i-1-s = i+j := by omega
  by_cases h : s < 0
  · rw [pair_left h,pair_left h,yx,yy c b]
    by_cases t : s = -1-j
    · rw [eq t]; by_cases u : a = c <;> simp [t,u]
    simp [e,t]
  rw [pair_right (le_of_not_gt h),pair_right (le_of_not_gt h),yy c b,yx,map_add]
  by_cases t : s = -1-j
  · rw [eq t]; by_cases u : a = c <;> simp [t,u]
  simp [e,t]

theorem act_x : J a b i (Xop c j v) =
    Xop c j (J a b i v) + if c = b then Xop a (i+j) v else 0 := by
  apply sub_eq_iff_eq_add'.mp
  rw [J,normal_apply,normal_apply,map_sum _ (finite_pair (tx a) (ty b) _ _ _),
      ← finsum_sub_distrib (finite_pair (tx a) (ty b) _ _ _)
        (map_finite _ (finite_pair (tx a) (ty b) _ _ _))]
  simp_rw [px]
  rw [finsum_eq_single _ (i+j) (fun s ne => ite_eq_right ne),ite_eq_left rfl]

theorem act_y : J a b i (Yop c j v) =
    Yop c j (J a b i v) - if a = c then Yop b (i+j) v else 0 := by
  have exchange {u t z : Poly I} (e : t - u = z) : u = t - z := by rw [← e]; abel
  apply exchange
  rw [J,normal_apply,normal_apply,map_sum _ (finite_pair (tx a) (ty b) _ _ _),
      ← finsum_sub_distrib (map_finite _ (finite_pair (tx a) (ty b) _ _ _))
        (finite_pair (tx a) (ty b) _ _ _)]
  simp_rw [py']
  rw [finsum_eq_single _ (-1-j) (fun s ne => ite_eq_right ne),ite_eq_left rfl]

theorem cross :
    J a b i (pair (Xop c) (Yop d) 0 j s v) - pair (Xop c) (Yop d) 0 j s (J a b i v) =
    (if c = b then pair (Xop a) (Yop d) i (i+j) (i+s) v else 0) -
    (if a = d then pair (Xop c) (Yop b) 0 (i+j) s v else 0) := by
  have e : i+j-1-(i+s) = j-1-s := by omega
  have f : i+j-1-s = i+(j-1-s) := by omega
  by_cases h : s < 0
  · simp only [pair_left h,pair_left (by omega : i+s < i),act_x,act_y,e,f,map_sub]
    split_ifs <;> (try simp only [map_zero]) <;> abel
  simp only [pair_right (le_of_not_gt h),pair_right (by omega : i ≤ i+s),act_y,act_x,e,f,map_add]
  split_ifs <;> (try simp only [map_zero]) <;> abel

theorem order_diff :
    normal (tx a) (ty b) i j v = J a b j v -
      if b = a ∧ j = 0 then (i:ℂ) • v else 0 := by
  let f := fun t => normal (tx a) (ty b) t j v
  let z := if b = a ∧ j = 0 then v else 0
  have e (t : ℤ) : f (t+1) - f t = -z := by
    change step f t = -z
    unfold f
    rw [normal_diff,diag,yx]
    simp only [show j-1-t+t = -1 ↔ j = 0 by omega]
    by_cases h : a = b
    · subst b; simp [z]
    simp [h,Ne.symm h,z]
  have t (k : ℤ) : f k = f 0 - (k:ℂ) • z := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [sub_eq_iff_eq_add.mp (e k),ih,Int.cast_add,Int.cast_one,add_smul,one_smul]
      abel
    | pred k ih =>
      have h := e (-(k:ℤ)-1)
      rw [sub_add_cancel,ih] at h
      have u : f (-(k:ℤ)-1) = (f 0 - (Int.cast (R := ℂ) (-(k:ℤ))) • z) - -z := by
        rw [← h]
        abel
      rw [u,Int.cast_sub,Int.cast_one,sub_smul,one_smul]
      abel
  change f i = f 0 - _
  rw [t i]
  simp only [z,apply_ite ((i:ℂ) • ·),smul_zero]

theorem currents :
    J a b i (J c d j v) - J c d j (J a b i v) =
      (if c = b then J a d (i+j) v else 0) - (if a = d then J c b (i+j) v else 0) -
        if c = b ∧ a = d ∧ i+j = 0 then (i:ℂ) • v else 0 := by
  have x := shift_finite (finite_pair (tx a) (ty d) i (i+j) v) i
  have y := finite_pair (tx c) (ty b) 0 (i+j) v
  have eq : (∑ᶠ s, pair (Xop a) (Yop d) i (i+j) (i+s) v) =
      normal (tx a) (ty d) i (i+j) v :=
    finsum_comp_equiv (Equiv.addLeft i) (f := fun s => pair (Xop a) (Yop d) i (i+j) s v)
  have aux (u : Poly I) : J c d j u = ∑ᶠ s, pair (Xop c) (Yop d) 0 j s u := rfl
  rw [aux,aux,map_sum _ (finite_pair (tx c) (ty d) _ _ _),
      ← finsum_sub_distrib (map_finite _ (finite_pair (tx c) (ty d) _ _ _))
        (finite_pair (tx c) (ty d) _ _ _)]
  simp_rw [cross]
  have e : (∑ᶠ s, pair (Xop c) (Yop b) 0 (i+j) s v) = J c b (i+j) v := rfl
  rw [order_diff] at eq
  by_cases h : c = b <;> by_cases k : a = d
  · subst c; subst d
    simp only [↓reduceIte,true_and]
    rw [finsum_sub_distrib x y,eq,e]
    simp only [true_and]
    abel
  · simp only [ite_eq_left h,sub_zero,eq,show d ≠ a from Ne.symm k,k,
      false_and, and_false,↓reduceIte]
  · simp only [ite_eq_left k,zero_sub,finsum_neg_distrib,e,h,false_and,↓reduceIte,sub_zero]
  simp [h,k]

end Fock
end

noncomputable section
namespace Fock
open Critical83 Matrix

abbrev P (n : ℕ) := Poly (Fin n × Fin n)

variable {n : ℕ}

def unit (a b : Fin n) (i : ℤ) : Module.End ℂ (P n) := ∑ u, J (a,u) (b,u) i

theorem unit_comm (a b c d : Fin n) (i j : ℤ) (v : P n) :
    unit a b i (unit c d j v) - unit c d j (unit a b i v) =
    (if c = b then unit a d (i+j) v else 0) - (if a = d then unit c b (i+j) v else 0) -
      (if c = b ∧ a = d ∧ i+j = 0 then ((n:ℂ)*(i:ℂ)) • v else 0) := by
  simp only [unit,LinearMap.sum_apply,map_sum]
  rw [Finset.sum_comm (f := fun t u => J (a,u) (b,u) i (J (c,t) (d,t) j v)),
    ← Finset.sum_sub_distrib]
  have h (u : Fin n) : (∑ t, J (a,u) (b,u) i (J (c,t) (d,t) j v)) -
      (∑ t, J (c,t) (d,t) j (J (a,u) (b,u) i v)) =
      (if c = b then J (a,u) (d,u) (i+j) v else 0) - (if a = d then J (c,u) (b,u) (i+j) v else 0) -
      (if c = b ∧ a = d ∧ i+j = 0 then (i:ℂ) • v else 0) := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single u]
    · rw [currents]
      simp
    · intro t _ ne
      rw [currents]
      simp [ne,Ne.symm ne]
    simp
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  split_ifs <;> simp only [mul_smul,Nat.cast_smul_eq_nsmul,Finset.sum_const_zero,smul_zero]

def act (i : ℤ) : mat n →ₗ[ℂ] Module.End ℂ (P n) where
  toFun x := ∑ a, ∑ b, x a b • unit a b i
  map_add' x y := by simp only [Matrix.add_apply, add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,mul_smul]

theorem act_apply (x : mat n) (i : ℤ) (v : P n) :
    act i x v = ∑ a, ∑ b, x a b • unit a b i v := by
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply]

theorem act_vac (x : mat n) (i : ℤ) (hi : 0 ≤ i) : act i x 1 = 0 := by
  simp only [act_apply,unit,LinearMap.sum_apply,vac _ _ _ hi,Finset.sum_const_zero,smul_zero]

theorem act_e (a b : Fin n) (i : ℤ) (v : P n) :
    act i (e a b) v = unit a b i v := by
  rw [act_apply,Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [e]
    · intro j _ h; simp [e,Ne.symm h]
    simp
  · intro j _ h; simp [e,Ne.symm h]
  simp

theorem e_mul (a b c d : Fin n) :
    e a b * e c d = if c = b then e a d else 0 := by
  by_cases h : c = b
  · subst c; simp [e]
  simp [e,h,Ne.symm h]

theorem e_trace (a b c d : Fin n) :
    trace (e a b * e c d) = if c = b ∧ a = d then 1 else 0 := by
  rw [e_mul]
  by_cases h : c = b <;> by_cases t : a = d <;> simp [e,h,t]

theorem extend_pair {M : Type} [AddCommGroup M] [Module ℂ M]
    (f : mat n → M) (hf : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (c : ℂ) x, f (c • x) = c • f x)
    (h : ∀ a b, f (e a b) = 0) (x : mat n) : f x = 0 := by
  induction x using Matrix.induction_on' with
  | h_zero => simpa using hs 0 0
  | h_add _ _ p q => rw [hf,p,q,add_zero]
  | h_std_basis i j c =>
    rw [show single i j c = c • e i j by simp [e,Matrix.smul_single],hs,h,smul_zero]

def defect (i j : ℤ) (v : P n) (x y : mat n) :=
    act i x (act j y v) - act j y (act i x v) - act (i+j) (x*y-y*x) v +
    trace (x*y) • ((if i+j = 0 then ((n:ℂ)*(i:ℂ)) else 0) • v)

theorem defect_zero (x y : mat n) (i j : ℤ) (v : P n) : defect i j v x y = 0 := by
  apply extend_pair (fun x => defect i j v x y) _ _ _ x
  · intro u t
    simp only [defect,map_add,LinearMap.add_apply,add_mul,mul_add,trace_add,add_smul,map_sub,LinearMap.sub_apply]
    abel
  · intro c u
    simp only [defect,map_smul,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,
      trace_smul,smul_eq_mul,mul_smul,smul_add,smul_sub,map_sub,LinearMap.sub_apply]
  intro a b
  apply extend_pair (defect i j v (e a b)) _ _ _ y
  · intro u t
    simp only [defect,map_add,LinearMap.add_apply,add_mul,mul_add,trace_add,add_smul,map_sub,LinearMap.sub_apply]
    abel
  · intro c u
    simp only [defect,map_smul,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,
      trace_smul,smul_eq_mul,mul_smul,smul_add,smul_sub,map_sub,LinearMap.sub_apply]
  intro c d
  rw [defect,act_e,act_e,act_e,act_e,unit_comm,e_trace,e_mul,e_mul,map_sub,LinearMap.sub_apply]
  simp only [eq_comm (a:=a) (b:=d)]
  by_cases h : c = b <;> by_cases k : d = a <;> by_cases g : i+j = 0 <;>
    simp only [h,k,g,true_and,false_and,and_false,↓reduceIte,act_e,map_zero,LinearMap.zero_apply,
      zero_smul,one_smul,smul_zero] <;> abel

theorem current_act (i j : ℤ) (x y : lieN n) (v : P n) :
    act i x.val (act j y.val v) - act j y.val (act i x.val v) =
    act (i+j) (⁅x,y⁆ : lieN n).val v +
      (if i+j = 0 then -(n:ℂ)*trace (x.val*y.val)*(i:ℂ) else 0) • v := by
  have h := defect_zero x.val y.val i j v
  unfold defect at h
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  rw [add_eq_zero_iff_eq_neg,sub_eq_iff_eq_add] at h
  rw [h,add_comm]
  congr 1
  split
  · rw [← mul_smul,← neg_smul]; congr 1; ring
  simp

end Fock
end

noncomputable section
namespace Fock
open Critical83
variable {n : ℕ}

theorem descend {X : Type} (s : FreeAlgebra ℂ X → FreeAlgebra ℂ X → Prop)
    (h : X → Module.End ℂ (P n)) (I : Submodule (RingQuot s) (RingQuot s))
    (rel : ∀ ⦃a b⦄, s a b → FreeAlgebra.lift ℂ h a = FreeAlgebra.lift ℂ h b)
    (S : Set X) (ann : ∀ x ∈ S, h x 1 = 0)
    (hI : I ≤ Submodule.span (RingQuot s)
      ((fun x => RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x)) '' S)) :
    ∃ F : (RingQuot s ⧸ I) →ₗ[ℂ] P n, F (I.mkQ 1) = 1 ∧
      ∀ x v, F (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x) • v) = h x (F v) := by
  let D := FreeAlgebra.lift ℂ h
  let B := RingQuot.liftAlgHom ℂ (s := s) ⟨D,rel⟩
  have eq (x) : B (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x)) = h x :=
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ D rel _).trans (FreeAlgebra.lift_ι_apply _ _)
  let G : RingQuot s →ₗ[ℂ] P n := {
    toFun := fun a => B a 1
    map_add' := by intro a b; rw [map_add,LinearMap.add_apply]
    map_smul' := by intro c a; rw [map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  have mult (u x) : G (u * x) = B u (G x) := by
    change B (u * x) 1 = _
    rw [map_mul]; rfl
  have vanish : I.restrictScalars ℂ ≤ LinearMap.ker G := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    have ha' := hI ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x,hx,rfl⟩ := h
      change B _ 1 = 0
      rw [eq]; exact ann x hx
    | zero => exact map_zero _
    | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
    | smul u x _ hx => rw [smul_eq_mul,mult,hx,map_zero]
  let F := (I.restrictScalars ℂ).liftQ G vanish
  have app (a) : F (I.mkQ a) = G a := rfl
  refine ⟨F,?_,?_⟩
  · change B 1 1 = 1
    rw [map_one B]; rfl
  intro x v
  obtain ⟨a,rfl⟩ := I.mkQ_surjective v
  rw [← map_smul]
  change G (_ * a) = h x (G a)
  rw [mult,eq]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def action (A : Curr n V) (w : V) (F : V →ₗ[ℂ] P n) : Prop :=
  F w = 1 ∧ ∀ (r : ℤ) (x : lieN n) v, F (A r x v) = act r x.val (F v)

end Fock
end

noncomputable section
namespace Fock
open MvPolynomial
open CriticalFields hiding map_sum
variable {I : Type} {p q : Poly I} {d : ℕ}
def cap (d : ℕ) (v : Poly I) : Prop :=
  ∀ r, d < r → homogeneousComponent r v = 0

theorem cap.zero (d : ℕ) : cap d (0 : Poly I) := fun _ _ => map_zero _

theorem cap.one : cap 0 (1 : Poly I) := by
  intro r hr
  rw [homogeneousComponent_of_mem (isHomogeneous_one (I × ℤ) ℂ),ite_eq_right (by omega)]

theorem cap.mono {k : ℕ} (h : cap d p) (le : d ≤ k) : cap k p :=
  fun r hr => h r (lt_of_le_of_lt le hr)

theorem cap.add (h : cap d p) (g : cap d q) : cap d (p+q) := by
  intro r hr
  rw [map_add,h _ hr,g _ hr,add_zero]

theorem cap.smul (h : cap d p) (a : ℂ) : cap d (a • p) := by
  intro r hr
  rw [map_smul,h _ hr,smul_zero]

theorem cap.neg (h : cap d p) : cap d (-p) := by
  intro r hr
  rw [map_neg,h _ hr,neg_zero]

theorem cap.sum {α : Type} {f : α → Poly I} {s : Finset α} (h : ∀ i ∈ s, cap d (f i)) :
    cap d (∑ i ∈ s, f i) := by
  intro r hr
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi r hr

theorem cap.fsum {f : ℤ → Poly I} (fin : Function.HasFiniteSupport f) (h : ∀ i, cap d (f i)) :
    cap d (∑ᶠ i, f i) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (show Function.support f ⊆ (↑fin.toFinset : Set ℤ) from fun _ hx => fin.mem_toFinset.mpr hx)]
  exact cap.sum fun _ _ => h _

theorem cap.deriv (h : cap d p) (x : I × ℤ) : cap d (pderiv x p) := by
  intro r hr
  rw [← sum_homogeneousComponent p,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : d < j
  · rw [h j hj,map_zero,map_zero]
  rw [homogeneousComponent_of_mem (IsHomogeneous.pderiv (i := x)
    (homogeneousComponent_isHomogeneous j p)),ite_eq_right (by omega)]

theorem top_mul (x : I × ℤ) (r : ℕ) (v : Poly I) :
    homogeneousComponent (r+1) (X x * v) = X x * homogeneousComponent r v := by
  rw [← sum_homogeneousComponent v,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [homogeneousComponent_of_mem ((isHomogeneous_X ℂ x).mul (homogeneousComponent_isHomogeneous i v)),
    homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous i v)]
  split_ifs <;> first | rfl | omega | rw [mul_zero]

theorem cap.x (h : cap d p) (i : I × ℤ) : cap (d+1) (X i * p) := by
  intro r hr
  cases r with
  | zero => omega
  | succ r => rw [top_mul,h r (by omega),mul_zero]

theorem cap.Xop (h : cap d p) (a : I) (i : ℤ) : cap (d+1) (Fock.Xop a i p) := by
  by_cases hi : i < 0
  · rw [Xneg _ hi]; exact h.x _
  rw [Xpos _ (by omega)]
  exact (h.deriv _).neg.mono (by omega)

theorem cap.Yop (h : cap d p) (a : I) (i : ℤ) : cap (d+1) (Fock.Yop a i p) := by
  by_cases hi : i < 0
  · rw [Yneg _ hi]; exact h.x _
  rw [Ypos _ (by omega)]
  exact (h.deriv _).mono (by omega)

theorem cap.J (h : cap d p) (a b : I) (i : ℤ) : cap (d+2) (Fock.J a b i p) := by
  rw [Fock.J,normal_apply]
  refine cap.fsum (finite_pair (tx a) (ty b) 0 i p) (fun s => ?_)
  by_cases hs : s < 0
  · rw [pair_left hs]; exact (h.Yop _ _).Xop _ _
  rw [pair_right (le_of_not_gt hs)]; exact (h.Xop _ _).Yop _ _

theorem component_J (h : cap d p) (a b : I) (i s : ℤ) :
    homogeneousComponent (d+2) (pair (Xop a) (Yop b) 0 i s p) =
      if s < 0 ∧ i-1-s < 0 then
        X (a,s) * (X (b,-1-(i-1-s)) * homogeneousComponent d p) else 0 := by
  by_cases hs : s < 0
  · rw [pair_left hs,Xneg _ hs,top_mul]
    by_cases ht : i-1-s < 0
    · rw [Yneg _ ht,top_mul,ite_eq_left ⟨hs,ht⟩]
    rw [Ypos _ (le_of_not_gt ht), (h.deriv _) _ (by omega),mul_zero,ite_eq_right (by simp [ht])]
  rw [pair_right (le_of_not_gt hs),Xpos _ (le_of_not_gt hs),ite_eq_right (by simp [hs])]
  exact ((h.deriv _).neg.Yop _ _) _ (by omega)

end Fock
end

noncomputable section
namespace Fock
open Critical83 MvPolynomial
open CriticalFields hiding map_sum
variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

def assign (f : ℕ → Fin n → Fin n → R) (p : (Fin n × Fin n) × ℤ) :=
  if p.2 < 0 then (if p.2 = -1 ∧ p.1.1 = p.1.2 then (1:R) else 0)
  else f p.2.toNat p.1.2 p.1.1

def extract (f : ℕ → Fin n → Fin n → R) (d : ℕ) : P n →ₗ[ℂ] R :=
  (aeval (assign f)).toLinearMap.comp (homogeneousComponent d)

theorem extract_eq (f : ℕ → Fin n → Fin n → R) (d : ℕ) (v : P n) :
    extract f d v = aeval (assign f) (homogeneousComponent d v) := rfl

theorem extract_zero (f : ℕ → Fin n → Fin n → R) {d k : ℕ} {v : P n} (h : cap k v)
    (hd : k < d) : extract f d v = 0 := by
  rw [extract_eq,h d hd,map_zero]

theorem extract_one (f : ℕ → Fin n → Fin n → R) : extract f 0 1 = 1 := by
  rw [extract_eq,homogeneousComponent_eq_self (isHomogeneous_one _ _),map_one]

theorem extract_J (f : ℕ → Fin n → Fin n → R) {d : ℕ} {v : P n} (h : cap d v)
    (a b u : Fin n) (r : ℕ) :
    extract f (d+2) (J (a,u) (b,u) (-1-r) v) =
      if a = u then f r u b * extract f d v else 0 := by
  have e (s : ℤ) : extract f (d+2) (pair (Xop (a,u)) (Yop (b,u)) 0 (-1-r) s v) =
      if s = -1 ∧ a = u then f r u b * extract f d v else 0 := by
    rw [extract_eq,component_J h]
    by_cases hs : s = -1
    · subst s
      rw [ite_eq_left (by constructor <;> omega),map_mul,map_mul,aeval_X,aeval_X,
        show -1-(-1-(r:ℤ)-1- -1) = (r:ℤ) by omega]
      by_cases ha : a = u <;> simp [assign,ha,extract_eq]
    split
    · rename_i ht
      rw [map_mul,aeval_X]
      simp [assign,ht.1,hs]
    simp [hs]
  rw [J,normal_apply]
  change (extract f (d+2)).toAddMonoidHom (∑ᶠ s, pair (Xop (a,u)) (Yop (b,u)) 0 (-1-r) s v) = _
  rw [(extract f (d+2)).toAddMonoidHom.map_finsum
    (finite_pair (tx (a,u)) (ty (b,u)) 0 (-1-r) v)]
  change (∑ᶠ s, extract f (d+2) (pair (Xop (a,u)) (Yop (b,u)) 0 (-1-r) s v)) = _
  simp_rw [e]
  rw [finsum_eq_single _ (-1) (fun s hs => ite_eq_right (fun t => hs t.1))]
  simp

theorem extract_act (f : ℕ → Fin n → Fin n → R) {d : ℕ} {v : P n} (h : cap d v)
    (x : mat n) (r : ℕ) :
    extract f (d+2) (act (-1-r) x v) =
    (∑ a, ∑ b, x a b • f r a b) * extract f d v := by
  rw [act_apply]
  simp only [unit,LinearMap.sum_apply,map_sum,map_smul,extract_J f h,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,Finset.sum_mul,smul_mul_assoc]

theorem cap.act {d : ℕ} {v : P n} (h : cap d v) (i : ℤ) (x : mat n) :
    cap (d+2) (Fock.act i x v) := by
  rw [act_apply]
  refine cap.sum (fun a _ => cap.sum (fun b _ => cap.smul ?_ _))
  rw [unit,LinearMap.sum_apply]
  exact cap.sum (fun u _ => h.J _ _ _)

end Fock
end

noncomputable section
namespace Fock
open Critical83 CriticalSymbols MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

abbrev Idx (n : ℕ) := ℕ × Fin n × Fin n
abbrev R (n : ℕ) := MvPolynomial (Idx n) ℂ
def lin (r : ℕ) : lieN n →ₗ[ℂ] R n where
  toFun x := ∑ a, ∑ b, x.val a b • X (r,a,b)
  map_add' x y := by
    change (∑ a, ∑ b, (x.val a b + y.val a b) • _) = _
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ a, ∑ b, (c * x.val a b) • _) = _
    simp only [mul_smul,RingHom.id_apply,Finset.smul_sum]

theorem lin_eq (r : ℕ) (x : lieN n) :
    lin r x = ∑ a, ∑ b, x.val a b • X (r,a,b) := rfl

variable (A : Curr n V) (w : V) (F : V →ₗ[ℂ] P n) (hF : action A w F)

include hF in
theorem cap_word (l : List (ℕ × lieN n)) : cap (2*l.length) (F (word A w l)) := by
  induction l with
  | nil => change cap (2*0) (F w); rw [hF.1,mul_zero]; exact cap.one
  | cons p l ih =>
    change cap (2*(l.length+1)) (F (A (-(p.1:ℤ)) p.2 (word A w l)))
    rw [hF.2,Nat.mul_succ]
    exact ih.act _ _

include hF in
theorem cap_fil {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) :
    cap (2*k) (F v) := by
  rw [filtration] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,_,hl,rfl⟩ := h
    exact (cap_word A w F hF l).mono (by omega)
  | zero => rw [map_zero]; exact cap.zero _
  | add _ _ _ _ a b => rw [map_add]; exact a.add b
  | smul c _ _ b => rw [map_smul]; exact b.smul _

def symb (k : ℕ) : V →ₗ[ℂ] R n :=
  (extract (fun r a b => X (r,a,b)) (2*k)).comp F

include hF in
theorem symb_lower {k : ℕ} {v : V} (hv : v ∈ filtration A w k) :
    symb F k v = 0 := by
  cases k with
  | zero => rw [show v = 0 from hv,map_zero]
  | succ k =>
    rw [symb,LinearMap.comp_apply]
    exact extract_zero (d := 2*(k+1)) (fun r a b => (X (r,a,b) : R n)) (cap_fil A w F hF hv) (by omega)

include hF in
theorem symb_vac : symb F 0 w = 1 := by
  rw [symb,LinearMap.comp_apply,hF.1,mul_zero,extract_one]

include hF in
theorem symb_act {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) (r : ℕ) (x : lieN n) :
    symb F (k+1) (A (-1-r) x v) = lin r x * symb F k v := by
  rw [symb,LinearMap.comp_apply,hF.2,Nat.mul_succ,extract_act _ (cap_fil A w F hF hv)]
  rfl

theorem vac_mem : w ∈ filtration A w 1 := word_fil A w [] (by simp)

theorem raise {k : ℕ} {v : V} (hv : v ∈ filtration A w k) (r : ℕ) (x : lieN n) :
    A (-1-r) x v ∈ filtration A w (k+1) := by
  rw [show (-1:ℤ)-r = -((r+1:ℕ):ℤ) by omega]
  exact filpush A w _ (by omega) _ _ _ hv

end Fock
end

/- Polynomial Taylor expansions and detection on the companion slice. -/

noncomputable section
namespace Fock
open MvPolynomial
variable {I : Type}

def van (u : I → ℂ) : ℕ → Submodule ℂ (MvPolynomial I ℂ)
  | 0 => LinearMap.ker (aeval u).toLinearMap
  | k+1 => LinearMap.ker (aeval u).toLinearMap ⊓
      ⨅ i, Submodule.comap (pderiv i).toLinearMap (van u k)

variable {u : I → ℂ} {p q : (MvPolynomial I ℂ)} {k : ℕ}

theorem van_step : p ∈ van u (k+1) ↔ aeval u p = 0 ∧ ∀ i, pderiv i p ∈ van u k := by
  rw [van,Submodule.mem_inf,Submodule.mem_iInf]
  rfl

theorem van_val (hp : p ∈ van u k) : aeval u p = 0 := by
  cases k with
  | zero => exact hp
  | succ k => exact (van_step.mp hp).1

theorem van_down (hp : p ∈ van u (k+1)) : p ∈ van u k := by
  induction k generalizing p with
  | zero => exact van_val hp
  | succ k ih => exact van_step.mpr ⟨van_val hp,fun i => ih ((van_step.mp hp).2 i)⟩

theorem van_mul (hp : p ∈ van u k) (q : (MvPolynomial I ℂ)) : q*p ∈ van u k := by
  induction k generalizing p q with
  | zero => change aeval u (q*p) = 0; rw [map_mul,van_val hp,mul_zero]
  | succ k ih =>
    refine van_step.mpr ⟨by rw [map_mul,van_val hp,mul_zero],?_⟩
    intro i
    rw [pderiv_mul]
    exact Submodule.add_mem _ (ih (van_down hp) _) (ih ((van_step.mp hp).2 i) _)

theorem van_grad (hp : p ∈ van u k) (i : I) (hq : aeval u q = 0) :
    q * pderiv i p ∈ van u k := by
  induction k generalizing p with
  | zero => change aeval u _ = 0; rw [map_mul,hq,zero_mul]
  | succ k ih =>
    refine van_step.mpr ⟨by rw [map_mul,hq,zero_mul],?_⟩
    intro j
    rw [pderiv_mul,pderiv_comm j i]
    exact Submodule.add_mem _ (van_mul ((van_step.mp hp).2 i) _) (ih ((van_step.mp hp).2 j))

theorem der_sum {α : Type} (s : Finset α) (f : α → (Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ))) (p : (MvPolynomial I ℂ)) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,← ih]; rfl

theorem der_expand (d : (Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ))) (p : (MvPolynomial I ℂ)) : d p = ∑ i ∈ p.vars, d (X i) * pderiv i p := by
  classical
  let f : I → (Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ)) := fun i => d (X i) • pderiv i
  have eq : d p = (∑ i ∈ p.vars, f i) p := by
    apply derivation_eq_of_forall_mem_vars
    intro i hi
    rw [der_sum,Finset.sum_eq_single_of_mem i hi]
    · change _ = d (X i) * pderiv i (X i)
      rw [pderiv_X_self,mul_one]
    intro j _ hj
    change d (X j) * pderiv j (X i) = 0
    rw [pderiv_X_of_ne (Ne.symm hj),mul_zero]
  rw [eq,der_sum]
  rfl

theorem tangent (hp : p ∈ van u k) (d e : (Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ))) (hd : d p = 0)
    (he : ∀ i, aeval u (e (X i)) = aeval u (d (X i))) : e p ∈ van u k := by
  have ha : e p = (e-d) p := by change _ = e p - d p; rw [hd,sub_zero]
  rw [ha,der_expand]
  apply Submodule.sum_mem
  intro i _
  apply van_grad hp i
  change aeval u (e (X i) - d (X i)) = 0
  rw [map_sub,he,sub_self]

theorem subst_deriv (f : I → (MvPolynomial I ℂ)) (d e : (Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ))) (h : ∀ i, d (f i) = aeval f (e (X i))) (p : (MvPolynomial I ℂ)) :
    d (aeval f p) = aeval f (e p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,derivation_C,map_zero]; exact derivation_C _ _
  | add p q a b => rw [map_add,map_add,map_add,map_add,a,b]
  | mul_X p i a =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,map_add,h,a]

def move (u : I → ℂ) : (MvPolynomial I ℂ) →ₐ[ℂ] (MvPolynomial I ℂ) := aeval fun i => X i + C (u i)

theorem move_deriv (i : I) (p : (MvPolynomial I ℂ)) : pderiv i (move u p) = move u (pderiv i p) := by
  classical
  apply subst_deriv
  intro j
  rw [map_add,pderiv_C,add_zero,pderiv_X,Pi.single_apply]
  split <;> simp

theorem taylor_zero (hp : ∀ k, p ∈ van u k) : p = 0 := by
  have hc (m : I →₀ ℕ) : ∀ q : (MvPolynomial I ℂ), (∀ k, q ∈ van u k) → (move u q).coeff m = 0 := by
    apply @Finsupp.induction I ℕ _ _ m
    · intro q hq
      have he : (aeval (0 : I → ℂ)).comp (move u) = aeval u := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [move]
      have hx := DFunLike.congr_fun he q
      rw [AlgHom.comp_apply,aeval_zero,van_val (hq 0)] at hx
      exact hx
    intro i a t _ ha' ih
    clear ha'
    rw [add_comm]
    induction a with
    | zero => simpa using ih
    | succ a ha =>
      intro q hq
      have h := ha (pderiv i q) (fun k => (van_step.mp (hq (k+1))).2 i)
      rw [← move_deriv,coeff_pderiv] at h
      rw [Finsupp.single_add,← add_assoc]
      exact (mul_eq_zero.mp h).resolve_right (by
        rw [← Nat.cast_add_one]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have h : move u p = 0 := by
    apply MvPolynomial.ext
    intro m
    rw [AddMonoidAlgebra.coeff_zero]
    exact hc m p hp
  have e : (move (-u)).comp (move u) = AlgHom.id ℂ (MvPolynomial I ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [move]
  have hx := DFunLike.congr_fun e p
  rw [AlgHom.comp_apply,h,map_zero] at hx
  exact hx.symm
end Fock
end

/- Commuting creation operators on the associated graded module. -/

noncomputable section
namespace Fock
open Critical83 CriticalSymbols MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable (A : Curr n V) (w : V)

abbrev packs := ∀ k : ℕ, filtration A w (k+1)

def lower : Submodule ℂ (packs A w) :=
  Submodule.ofLinearComb {u : packs A w | ∀ i, (u i).val ∈ filtration A w i}
    ⟨0, fun i => Submodule.zero_mem (filtration A w i)⟩
    fun _ h _ k a b i => Submodule.add_mem (filtration A w i)
      (Submodule.smul_mem _ a (h i)) (Submodule.smul_mem _ b (k i))

abbrev graded := packs A w ⧸ lower A w

def emb (k : ℕ) (v : V) (h : v ∈ filtration A w (k+1)) : packs A w :=
  fun j => if e : j = k then ⟨v,e.symm ▸ h⟩ else 0

theorem emb_val (k : ℕ) (v : V) (h : v ∈ filtration A w (k+1)) (j : ℕ) :
    (emb A w k v h j).val = if j = k then v else 0 := by
  by_cases e : j = k <;> simp [emb,e]

def layer (k : ℕ) (v : V) (h : v ∈ filtration A w (k+1)) : graded A w :=
  (lower A w).mkQ (emb A w k v h)

theorem layer_zero (k : ℕ) (v : V) (h : v ∈ filtration A w (k+1)) :
    layer A w k v h = 0 ↔ v ∈ filtration A w k := by
  rw [layer,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro ha
    have hv : (emb A w k v h k).val ∈ filtration A w k := ha k
    rwa [emb_val,ite_eq_left rfl] at hv
  intro hv j
  rw [emb_val]
  by_cases e : j = k
  · subst j; rwa [ite_eq_left rfl]
  rw [ite_eq_right e]
  exact Submodule.zero_mem _

theorem layer_add (k : ℕ) {v u : V} (hv : v ∈ filtration A w (k+1)) (hu : u ∈ filtration A w (k+1)) :
    layer A w k (v+u) (Submodule.add_mem _ hv hu) = layer A w k v hv + layer A w k u hu := by
  unfold layer
  rw [← map_add]
  apply congrArg
  funext j
  apply Subtype.ext
  change (emb A w k _ _ j).val = (emb A w k v hv j).val + (emb A w k u hu j).val
  simp only [emb_val]
  split <;> simp

theorem layer_smul (k : ℕ) (c : ℂ) {v : V} (hv : v ∈ filtration A w (k+1)) :
    layer A w k (c • v) (Submodule.smul_mem _ c hv) = c • layer A w k v hv := by
  unfold layer
  rw [← map_smul]
  apply congrArg
  funext j
  apply Subtype.ext
  change (emb A w k _ _ j).val = c • (emb A w k v hv j).val
  simp only [emb_val]
  split <;> simp

def shiftFn (r : ℕ) (x : lieN n) (u : packs A w) : packs A w
  | 0 => 0
  | k+1 => ⟨A (-1-r) x (u k).val,by
      rw [show (-1:ℤ)-r = -((r+1:ℕ):ℤ) by omega]
      exact filpush A w _ (by omega) _ _ _ (u k).property⟩

def shift (r : ℕ) (x : lieN n) : Module.End ℂ (packs A w) where
  toFun := shiftFn A w r x
  map_add' u v := by
    funext i
    cases i with
    | zero => simp [shiftFn]
    | succ i => exact Subtype.ext (map_add (A (-1-r) x) (u i).val (v i).val)
  map_smul' c u := by
    funext i
    cases i with
    | zero => simp [shiftFn]
    | succ i => exact Subtype.ext (map_smul (A (-1-r) x) c (u i).val)

theorem shift_stable (r : ℕ) (x : lieN n) :
    lower A w ≤ Submodule.comap (shift A w r x) (lower A w) := by
  intro u hu
  change shift A w r x u ∈ lower A w
  intro j
  cases j with
  | zero => exact Submodule.zero_mem _
  | succ k =>
    change A (-1-r) x (u k).val ∈ filtration A w (k+1)
    rw [show (-1:ℤ)-r = -((r+1:ℕ):ℤ) by omega]
    exact filpush A w _ (by omega) _ _ _ (hu k)

def create (r : ℕ) (x : lieN n) : Module.End ℂ (graded A w) :=
  (lower A w).mapQ (lower A w) (shift A w r x) (shift_stable A w r x)

theorem create_comm (H : affine A) (r s : ℕ) (x y : lieN n) :
    Commute (create A w r x) (create A w s y) := by
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (lower A w).mkQ_surjective v
  change (lower A w).mkQ (shift A w r x (shift A w s y u)) =
    (lower A w).mkQ (shift A w s y (shift A w r x u))
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  intro j
  match j with
  | 0 => exact Submodule.sub_mem _ (Submodule.zero_mem _) (Submodule.zero_mem _)
  | 1 =>
    change A (-1-r) x 0 - A (-1-s) y 0 ∈ _
    rw [map_zero,map_zero,sub_zero]; exact Submodule.zero_mem _
  | k+2 =>
    change A (-1-r) x (A (-1-s) y (u k).val) - A (-1-s) y (A (-1-r) x (u k).val) ∈ _
    rw [show (-1:ℤ)-r = -((r+1:ℕ):ℤ) by omega,show (-1:ℤ)-s = -((s+1:ℕ):ℤ) by omega]
    exact permute_symbol A w H _ _ (by omega) (by omega) x y _ _ (u k).property

theorem create_layer (r : ℕ) (x : lieN n) (k : ℕ) {v : V} (h : v ∈ filtration A w (k+1))
    (h' : A (-1-r) x v ∈ filtration A w (k+1+1)) :
    create A w r x (layer A w k v h) = layer A w (k+1) (A (-1-r) x v) h' := by
  change (lower A w).mkQ (shift A w r x (emb A w k v h)) = _
  rw [layer]
  apply congrArg
  funext j
  apply Subtype.ext
  cases j with
  | zero => rw [emb_val,ite_eq_right (by omega)]; rfl
  | succ j =>
    change A (-1-r) x (emb A w k v h j).val = _
    rw [emb_val,emb_val]
    by_cases e : j = k <;> simp [e]

end Fock
end

noncomputable section
namespace Fock
open Critical83
set_option maxHeartbeats 1600000 in
theorem vacuum_action :
∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
∀ (A : Curr n V),
  (∀ i x v, A i x v = mode i x • v) →
  ∃ F : V →ₗ[ℂ] P n, action A vac F := by
  intro n hn g FA ιF rel U πU mode Iplus V vac A ha
  let h : ℤ × g → Module.End ℂ (P n) := fun z => act z.1 z.2.val
  let S : Set (ℤ × g) := { z | 0 ≤ z.1 }
  have eq : ∀ ⦃a b⦄, rel a b → FreeAlgebra.lift ℂ h a = FreeAlgebra.lift ℂ h b := by
    rintro a b (⟨i,j,x,y,rfl,rfl⟩|⟨i,x,y,rfl,rfl⟩|⟨i,c,x,rfl,rfl⟩)
    · simp only [ιF,map_sub,map_mul,map_add,map_smul,map_one,FreeAlgebra.lift_ι_apply]
      apply LinearMap.ext
      intro v
      exact current_act i j x y v
    · simp only [ιF,map_add,FreeAlgebra.lift_ι_apply]
      exact map_add (act i) x.val y.val
    · simp only [ιF,map_smul,FreeAlgebra.lift_ι_apply]
      exact map_smul (act i) c x.val
  have hi : Iplus ≤ Submodule.span U ((fun x => πU (ιF x)) '' S) := by
    apply Submodule.span_mono
    rintro v ⟨r,x,rfl⟩
    exact ⟨(r,x),show 0 ≤ (r:ℤ) by omega,rfl⟩
  obtain ⟨F,hF,hx⟩ := descend rel h Iplus eq S (fun z hz => act_vac z.2.val z.1 hz) hi
  refine ⟨F,hF,?_⟩
  intro i x v
  rw [ha]
  exact hx (i,x) v
end Fock
end

noncomputable section
namespace Fock
open Critical83 CriticalSymbols MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable (hn : 2 ≤ n) (A : Curr n V) (w : V)

def creations (r : ℕ) : lieN n →ₗ[ℂ] Module.End ℂ (graded A w) where
  toFun := create A w r
  map_add' x y := by
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (lower A w).mkQ_surjective v
    change (lower A w).mkQ (shift A w r (x+y) u) =
      (lower A w).mkQ (shift A w r x u) + (lower A w).mkQ (shift A w r y u)
    rw [← map_add]
    apply congrArg
    funext j
    apply Subtype.ext
    cases j with
    | zero => exact (add_zero (0:V)).symm
    | succ j =>
      change A (-1-r) (x+y) (u j).val = A (-1-r) x (u j).val + A (-1-r) y (u j).val
      rw [map_add,LinearMap.add_apply]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (lower A w).mkQ_surjective v
    change (lower A w).mkQ (shift A w r (c • x) u) =
      c • (lower A w).mkQ (shift A w r x u)
    rw [← map_smul]
    apply congrArg
    funext j
    apply Subtype.ext
    cases j with
    | zero => exact (show c • (0:V) = 0 by rw [smul_zero]).symm
    | succ j =>
      change A (-1-r) (c • x) (u j).val = c • A (-1-r) x (u j).val
      rw [map_smul,LinearMap.smul_apply]

include hn in
theorem polynomial_action (H : affine A) :
    ∃ B : R n →ₐ[ℂ] Module.End ℂ (graded A w), ∀ r x, B (lin r x) = create A w r x := by
  let Y : Idx n → Module.End ℂ (graded A w) := fun z => creations A w z.1 (E hn z.2.1 z.2.2)
  let C := Algebra.adjoin ℂ (Set.range Y)
  have hc : IsMulCommutative C := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact create_comm A w H i.1 j.1 (E hn i.2.1 i.2.2) (E hn j.2.1 j.2.2)
  let _ : CommRing C := { (inferInstance : Ring C) with mul_comm := isMulCommutative_iff.mp hc }
  let Z : Idx n → C := fun i => ⟨Y i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let B := C.val.comp (aeval Z)
  have hx (i) : B (X i) = Y i := by rw [AlgHom.comp_apply,aeval_X]; rfl
  refine ⟨B,?_⟩
  intro r x
  rw [lin_eq]
  simp only [map_sum,map_smul,hx]
  change (∑ a, ∑ b, x.val a b • creations A w r (E hn a b)) = _
  have he := congrArg (creations A w r) (expandE hn x)
  simp only [map_sum,map_smul] at he
  exact he

variable (F : V →ₗ[ℂ] P n) (hF : action A w F)
variable (B : R n →ₐ[ℂ] Module.End ℂ (graded A w))
variable (hB : ∀ r x, B (lin r x) = create A w r x)
def ground := layer A w 0 w (vac_mem A w)

include hF hB in
theorem invert_word (l : List (ℕ × lieN n)) (hp : ∀ p ∈ l, 1 ≤ p.1) :
    B (symb F l.length (word A w l)) (ground A w) =
    layer A w l.length (word A w l) (word_fil A w _ hp) := by
  induction l with
  | nil =>
    change B (symb F 0 w) (ground A w) = ground A w
    rw [symb_vac A w F hF,map_one B]; rfl
  | cons p l ih =>
    have hr : 1 ≤ p.1 := hp _ List.mem_cons_self
    have hl : ∀ p ∈ l, 1 ≤ p.1 := fun _ hm => hp _ (List.mem_cons_of_mem _ hm)
    have h := word_fil A w l hl
    have e : -(p.1:ℤ) = -1-((p.1-1:ℕ):ℤ) := by omega
    have q : word A w (p::l) = A (-1-((p.1-1:ℕ):ℤ)) p.2 (word A w l) := by rw [← e]; rfl
    have hh := raise A w h (p.1-1) p.2
    have eq : B (symb F (l.length+1) (A (-1-((p.1-1:ℕ):ℤ)) p.2 (word A w l))) (ground A w) =
        layer A w (l.length+1) _ hh := by
      rw [symb_act A w F hF h,map_mul,hB,mul_apply_eq_comp,ih hl,create_layer _ _ _ _ _ h hh]
    exact (show ∀ (u : V) (_ : u = A (-1-((p.1-1:ℕ):ℤ)) p.2 (word A w l))
      (hu : u ∈ filtration A w (l.length+1+1)),
      B (symb F (l.length+1) u) (ground A w) = layer A w (l.length+1) u hu from
        by rintro _ rfl _; exact eq) _ q _

include hF hB in
theorem invert {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) :
    B (symb F k v) (ground A w) = layer A w k v hv := by
  have hs := hv
  revert hv
  rw [filtration] at hs
  induction hs using Submodule.span_induction with
  | mem v h =>
    obtain ⟨l,hp,hl,rfl⟩ := h
    intro hv
    rcases hl.eq_or_lt with rfl|hl
    · exact invert_word A w F hF B hB l hp
    have hm := filmono A w (show l.length+1 ≤ k by omega) (word_fil A w _ hp)
    rw [symb_lower A w F hF hm,map_zero,LinearMap.zero_apply,(layer_zero _ _ _ _ hv).mpr hm]
  | zero =>
    intro hv
    rw [map_zero,map_zero,LinearMap.zero_apply,(layer_zero _ _ _ _ hv).mpr (Submodule.zero_mem _)]
  | add x y hx hy a b =>
    intro hv
    have hx' : x ∈ filtration A w (k+1) := by rw [filtration]; exact hx
    have hy' : y ∈ filtration A w (k+1) := by rw [filtration]; exact hy
    rw [map_add,map_add,LinearMap.add_apply,a hx',b hy',layer_add]
  | smul c x hx a =>
    intro hv
    have hx' : x ∈ filtration A w (k+1) := by rw [filtration]; exact hx
    rw [map_smul,map_smul,LinearMap.smul_apply,a hx',layer_smul]

include hn hF in
theorem pbw (H : affine A) {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) :
    symb F k v = 0 ↔ v ∈ filtration A w k := by
  refine ⟨?_,symb_lower A w F hF⟩
  obtain ⟨B,hB⟩ := polynomial_action hn A w H
  intro e
  apply (layer_zero A w k v hv).mp
  rw [← invert A w F hF B hB hv,e,map_zero,LinearMap.zero_apply]
end Fock
end

/- Infinitesimal current actions on polynomial symbols. -/

noncomputable section
namespace Fock
open Critical83 CriticalSymbols MvPolynomial
open CriticalFields hiding map_sum
variable {n : ℕ} (hn : 2 ≤ n)

def adj (i : ℕ) (x : lieN n) : Derivation ℂ (R n) (R n) :=
  mkDerivation ℂ fun z => if i ≤ z.1 then lin (z.1-i) ⁅x,E hn z.2.1 z.2.2⁆ else 0

def centerD (i : ℕ) : Derivation ℂ (R n) (R n) :=
  mkDerivation ℂ fun z => if i = z.1 ∧ z.2.1 = z.2.2 then 1 else 0

theorem adj_lin (i r : ℕ) (x y : lieN n) :
    adj hn i x (lin r y) = if i ≤ r then lin (r-i) ⁅x,y⁆ else 0 := by
  have h := congrArg (fun z => lin (r-i) ⁅x,z⁆) (expandE hn y)
  simp only [lie_sum,lie_smul,map_sum,map_smul] at h
  rw [lin_eq]
  by_cases e : i ≤ r <;>
    simp only [adj,map_sum,Derivation.map_smul,mkDerivation_X,e,↓reduceIte,smul_zero,Finset.sum_const_zero]
  exact h

theorem center_lin (i r : ℕ) (y : lieN n) : centerD i (lin r y) = 0 := by
  rw [lin_eq]
  by_cases h : i = r
  · simp only [centerD,map_sum,Derivation.map_smul,mkDerivation_X,h,true_and,smul_ite,smul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,← Finset.sum_smul]
    rw [show ∑ a, y.val a a = 0 from tr0 y,zero_smul]
  simp [centerD,h,Derivation.map_smul]

variable {V : Type} [AddCommGroup V] [Module ℂ V] (A : Curr n V) (w : V)
variable (F : V →ₗ[ℂ] P n) (hF : action A w F)
variable (H : affine A) (hw : highest (ops A) w)

theorem filtered_induction (Q : ℕ → V → Prop) (h0 : Q 0 w)
    (hz : ∀ k, Q k 0)
    (hl : ∀ k u, u ∈ filtration A w k → Q k u)
    (ha : ∀ k u v, Q k u → Q k v → Q k (u+v))
    (hs : ∀ k (c : ℂ) v, Q k v → Q k (c • v))
    (hr : ∀ k v, v ∈ filtration A w (k+1) → Q k v →
      ∀ r : ℕ, ∀ x, Q (k+1) (A (-1-r) x v))
    {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) : Q k v := by
  rw [filtration] at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨l,hp,hk,rfl⟩ := h
    rcases hk.eq_or_lt with rfl|e
    · induction l with
      | nil => exact h0
      | cons p l ih =>
        have hi : 1 ≤ p.1 := hp _ List.mem_cons_self
        have hp' : ∀ p ∈ l, 1 ≤ p.1 := fun _ hm => hp _ (List.mem_cons_of_mem _ hm)
        change Q (l.length+1) (A (-(p.1:ℤ)) p.2 (word A w l))
        rw [show -(p.1:ℤ) = -1-((p.1-1:ℕ):ℤ) by omega]
        exact hr _ _ (word_fil A w _ hp') (ih hp' le_rfl) _ _
    exact hl k _ (filmono A w (show l.length+1 ≤ k by omega) (word_fil A w _ hp))
  | zero => exact hz _
  | add _ _ _ _ a b => exact ha _ _ _ a b
  | smul c _ _ a => exact hs _ _ _ a

include hF in
theorem symb_center (i : ℕ) {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) :
    centerD i (symb F k v) = 0 := by
  refine filtered_induction A w (fun k v => centerD i (symb F k v) = 0) ?_ ?_ ?_ ?_ ?_ ?_ hv
  · rw [symb_vac A w F hF,Derivation.map_one_eq_zero]
  · intro k; rw [map_zero,map_zero]
  · intro k v h; rw [symb_lower A w F hF h,map_zero]
  · intro k u v a b; rw [map_add,map_add,a,b,zero_add]
  · intro k c v a; rw [map_smul,Derivation.map_smul,a,smul_zero]
  intro k v h a r x
  rw [symb_act A w F hF h,Derivation.leibniz,a,center_lin,smul_zero,smul_zero,zero_add]

include hF H hw in
theorem symb_adj (i : ℕ) (x : lieN n) {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) :
    symb F k (A i x v) = adj hn i x (symb F k v) := by
  refine filtered_induction A w (fun k v => symb F k (A i x v) = adj hn i x (symb F k v))
    ?_ ?_ ?_ ?_ ?_ ?_ hv
  · rw [symb_vac A w F hF,Derivation.map_one_eq_zero,show A (i:ℤ) x w = 0 from hw _ _ (by omega),
      map_zero]
  · intro k; rw [map_zero,map_zero,map_zero]
  · intro k v h
    rw [symb_lower A w F hF (pos_stable A w H hw _ _ h i (by omega) x),
      symb_lower A w F hF h,map_zero]
  · intro k u v a b; rw [map_add,map_add,map_add,map_add,a,b]
  · intro k c v a; rw [map_smul,map_smul,map_smul,Derivation.map_smul,a]
  intro k v h a r y
  rw [H.eqn A,map_add,map_add,map_smul,symb_lower A w F hF h,smul_zero,add_zero,
    symb_act A w F hF (pos_stable A w H hw _ _ h i (by omega) x),a,
    symb_act A w F hF h,Derivation.leibniz,adj_lin,smul_eq_mul,smul_eq_mul]
  by_cases e : i ≤ r
  · rw [ite_eq_left e,show (i:ℤ)+(-1-r) = -1-((r-i:ℕ):ℤ) by omega,symb_act A w F hF h,
      mul_comm (lin _ ⁅x,y⁆)]
  rw [ite_eq_right e,mul_zero,symb_lower A w F hF (pos_stable A w H hw _ _ h _ (by omega) _)]

include hn H hw in
theorem all_modes {k : ℕ} {v : V} (h0 : ∀ x, A 0 x v ∈ filtration A w k)
    (h1 : ∀ x, A 1 x v ∈ filtration A w k) (i : ℕ) (x : lieN n) :
    A (i:ℤ) x v ∈ filtration A w k := by
  induction i generalizing x with
  | zero => exact h0 x
  | succ i ih =>
    apply perfect hn A _ _ _ _ x
    intro y z
    rw [Nat.cast_succ,add_comm]
    have e := H.eqn A y z 1 i v
    rw [ite_eq_right (by omega : (1:ℤ)+i ≠ 0),zero_smul,add_zero,← sub_eq_iff_eq_add'] at e
    rw [← e]
    exact Submodule.sub_mem _ (pos_stable A w H hw _ _ (ih z) _ (by omega) _)
      (pos_stable A w H hw _ _ (h1 y) _ (by omega) _)

end Fock
end

noncomputable section
namespace Fock
open Critical83 MvPolynomial

variable {n : ℕ}
abbrev Params (n : ℕ) := MvPolynomial (Fin (n-1) × ℕ) ℂ

def jordan (z : Idx n) : ℂ :=
  if z.1 = 0 ∧ z.2.1.val = z.2.2.val+1 then 1 else 0

def entry (z : Idx n) : Params n :=
  if h : z.2.1.val = 0 ∧ z.2.2.val ≠ 0 then
    X (⟨z.2.2.val-1,by omega⟩,z.1) else C (jordan z)

def restrict : R n →ₐ[ℂ] Params n := aeval entry

theorem at_zero (p : R n) : aeval (0 : Fin (n-1) × ℕ → ℂ) (restrict p) = aeval jordan p := by
  have e : (aeval (0 : Fin (n-1) × ℕ → ℂ)).comp (restrict (n := n)) = aeval jordan := by
    apply MvPolynomial.algHom_ext
    rintro ⟨r,a,b⟩
    rw [AlgHom.comp_apply,restrict,aeval_X,aeval_X,entry]
    split
    · rename_i h
      rw [aeval_X]
      exact (ite_eq_right (by dsimp at h; omega :
        ¬ (r = 0 ∧ a.val = b.val+1))).symm
    rw [aeval_C]; rfl
  exact DFunLike.congr_fun e p

theorem restrict_row {p : R n} (h : restrict p = 0) (r : ℕ) (a b : Fin n)
    (ha : a.val = 0) (hb : b.val ≠ 0) : restrict (pderiv (r,a,b) p) = 0 := by
  let j : Fin (n-1) := ⟨b.val-1,by omega⟩
  have e (z : Idx n) : pderiv (j,r) (entry z) = restrict (pderiv (r,a,b) (X z)) := by
    obtain ⟨s,c,d⟩ := z
    rw [pderiv_X,Pi.single_apply,entry]
    split
    · rename_i hh
      dsimp at hh
      rw [pderiv_X,Pi.single_apply]
      split_ifs <;> first | rw [map_zero] | rw [map_one]
      all_goals simp only [Prod.mk.injEq,Fin.ext_iff,j] at *; omega
    rename_i hh
    rw [pderiv_C,ite_eq_right (by rintro eq; cases eq; exact hh ⟨ha,hb⟩),map_zero]
  have eq (q : R n) : pderiv (j,r) (restrict q) = restrict (pderiv (r,a,b) q) := by
    induction q using MvPolynomial.induction_on with
    | C c => rw [restrict,aeval_C,pderiv_C,map_zero]; exact pderiv_C
    | add _ _ x y => rw [map_add,map_add,map_add,map_add,x,y]
    | mul_X q i ih =>
      rw [map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,ih]
      rw [show restrict (X i) = entry i from aeval_X entry i,e]
  rw [← eq,h,map_zero]

variable (hn : 2 ≤ n)
theorem eval_lin_E {B : Type} [CommRing B] [Algebra ℂ B] (f : Idx n → B)
    (r : ℕ) (a b : Fin n) (h : ∀ i : Fin n, f (r,i,i) = 0) :
    aeval f (lin r (E hn a b)) = f (r,a,b) := by
  rw [lin_eq]
  simp only [map_sum,map_smul,aeval_X]
  simp only [evalE,Matrix.sub_apply,Matrix.smul_apply,
    sub_smul,Finset.sum_sub_distrib]
  have e (i j : Fin n) :
      ((if a = b then (n:ℂ)⁻¹ else 0) • (1 : mat n) i j) • f (r,i,j) = 0 := by
    by_cases t : i = j
    · subst j; rw [h,smul_zero]
    simp [t]
  simp only [e,Finset.sum_const_zero,sub_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Critical83.e]
    · intro j _ hj; simp [Critical83.e,Ne.symm hj]
    simp
  · intro j _ hj; simp [Critical83.e,Ne.symm hj]
  simp

theorem restricted_E (r : ℕ) (a b : Fin n) :
    restrict (lin r (E hn a b)) = entry (r,a,b) := by
  apply eval_lin_E
  intro i
  simp [entry,jordan]

theorem adj_jordan (r : ℕ) (a b : Fin n) (s : ℕ) (c d : Fin n) :
    aeval jordan (adj hn r (E hn a b) (X (s,c,d))) =
      (if r = s ∧ c = b ∧ a.val = d.val+1 then 1 else 0) -
      (if r = s ∧ d = a ∧ c.val = b.val+1 then 1 else 0) := by
  have h (i j : Fin n) : aeval jordan (lin (s-r) (E hn i j)) = jordan (s-r,i,j) :=
    eval_lin_E hn _ _ _ _ (by intro t; simp [jordan])
  rw [adj,mkDerivation_X]
  by_cases t : r ≤ s
  · rw [ite_eq_left t,br_units,map_sub,map_sub]
    have eq (i j : Fin n) : aeval jordan (lin (s-r) (E hn i j)) =
        if r = s ∧ i.val = j.val+1 then 1 else 0 := by
      rw [h,jordan]; simp only [show s-r = 0 ↔ r = s by omega]
    by_cases e : c = b <;> by_cases f : d = a <;> simp [e,f,eq]
  simp [t,show r ≠ s by omega]

end Fock
end

noncomputable section
namespace Fock
open Critical83 MvPolynomial
variable {n k : ℕ} (hn : 2 ≤ n) {p : R n}

def prev (a : Fin n) : Fin n := ⟨a.val-1,by omega⟩
def stepD (r : ℕ) (a b : Fin n) : Derivation ℂ (R n) (R n) :=
  (if b.val = 0 then 0 else pderiv (r,prev a,prev b)) - pderiv (r,a,b)

theorem stepD_def (r : ℕ) (a b : Fin n) (p : R n) :
    stepD r a b p =
    (if b.val = 0 then 0 else pderiv (r,prev a,prev b) p) - pderiv (r,a,b) p := by
  rw [stepD]
  split <;> rfl

theorem stepD_at (r : ℕ) (a b : Fin n) (ha : a.val ≠ 0) (z : Idx n) :
    aeval jordan (stepD r a b (X z)) = aeval jordan (adj hn r (E hn b (prev a)) (X z)) := by
  obtain ⟨s,c,d⟩ := z
  rw [stepD_def,map_sub,adj_jordan]
  congr 1
  · by_cases hb : b.val = 0
    · simp [hb]
    rw [ite_eq_right hb,pderiv_X,Pi.single_apply]
    split_ifs <;> simp only [Prod.mk.injEq,Fin.ext_iff,prev,map_zero,map_one] at * <;>
      omega
  rw [pderiv_X,Pi.single_apply]
  split_ifs <;> simp only [Prod.mk.injEq,Fin.ext_iff,prev,map_zero,map_one] at * <;>
    omega

theorem centerD_apply (r : ℕ) (p : R n) :
    centerD r p = ∑ a, pderiv (r,a,a) p := by
  rw [← der_sum Finset.univ (fun a : Fin n => pderiv (r,a,a))]
  suffices centerD r = ∑ a : Fin n, (pderiv (r,a,a) : Derivation ℂ (R n) (R n)) by rw [this]
  apply derivation_ext
  rintro ⟨s,c,d⟩
  rw [der_sum,centerD,mkDerivation_X,Finset.sum_eq_single c]
  · simp [Pi.single_apply,eq_comm]
  · intro j _ hj; simp [Ne.symm hj]
  simp

theorem stepD_comm (r : ℕ) (a b : Fin n) (z : Idx n) (p : R n) :
    stepD r a b (pderiv z p) = pderiv z (stepD r a b p) := by
  rw [stepD_def,stepD_def,map_sub]
  split <;> simp only [map_zero,pderiv_comm z]

theorem centerD_comm (r : ℕ) (z : Idx n) (p : R n) :
    centerD r (pderiv z p) = pderiv z (centerD r p) := by
  rw [centerD_apply,centerD_apply,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => pderiv_comm _ _ _)

def edges (k : ℕ) (p : R n) : Prop :=
  ∀ (r : ℕ) (a b : Fin n), a.val ≠ 0 → stepD r a b p ∈ van jordan k

include hn in
theorem diag_mem (h : edges k p) (hc : ∀ r, centerD r p = 0) (r : ℕ) (o : Fin n)
    (ho : o.val = 0) : pderiv (r,o,o) p ∈ van jordan k := by
  have diff (a : Fin n) : pderiv (r,o,o) p - pderiv (r,a,a) p ∈ van jordan k := by
    induction a using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
    | h a ih =>
      by_cases ha : a.val = 0
      · rw [show a = o by omega,sub_self]; exact Submodule.zero_mem _
      have e := h r a a ha
      rw [stepD_def,ite_eq_right ha] at e
      have t := Submodule.add_mem (van jordan k)
        (ih (prev a) (show (prev a).val < a.val by dsimp [prev]; omega)) e
      rwa [sub_add_sub_cancel] at t
  have t := Submodule.sum_mem (van jordan k) (t := Finset.univ) (fun a _ => diff a)
  rw [Finset.sum_sub_distrib,← centerD_apply,hc,sub_zero,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ] at t
  have e : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have u := Submodule.smul_mem (van jordan k) (n:ℂ)⁻¹ t
  rwa [inv_smul_smul₀ e] at u

include hn in
theorem ascend (h : edges k p) (hc : ∀ r, centerD r p = 0) (hs : restrict p = 0) :
    p ∈ van jordan (k+1) := by
  have zero_at {v : R n} (hv : restrict v = 0) : aeval jordan v = 0 := by
    rw [← at_zero,hv,map_zero]
  induction k generalizing p
  all_goals
    apply van_step.mpr
    refine ⟨zero_at hs,?_⟩
    rintro ⟨r,a,b⟩
    induction a using WellFounded.induction (measure (fun i : Fin n => i.val)).wf generalizing b with
    | h a step =>
      by_cases ha : a.val = 0
      · by_cases hb : b.val = 0
        · rw [show b = a by omega]; exact diag_mem hn h hc r a ha
        have he := restrict_row hs r a b ha hb
        first
        | exact (zero_at he : aeval jordan (pderiv (r,a,b) p) = 0)
        | rename_i l ih
          refine ih ?_ ?_ he
          · intro s c d hd
            rw [stepD_comm]
            exact (van_step.mp (h s c d hd)).2 _
          intro s
          rw [centerD_comm,hc,map_zero]
      have e := h r a b ha
      rw [stepD_def] at e
      have z := Submodule.sub_mem _ (show (if b.val = 0 then 0 else pderiv (r,prev a,prev b) p) ∈
          van jordan _ from by
        split
        · exact Submodule.zero_mem _
        exact step (prev a) (show (prev a).val < a.val by dsimp [prev]; omega) _) e
      rwa [sub_sub_cancel] at z

theorem detect (h : ∀ r x, adj hn r x p = 0) (hc : ∀ r, centerD r p = 0)
    (hs : restrict p = 0) : p = 0 := by
  apply taylor_zero (u := jordan)
  intro k
  induction k with
  | zero => change aeval jordan p = 0; rw [← at_zero,hs,map_zero]
  | succ k ih =>
    apply ascend hn _ hc hs
    intro r a b ha
    exact tangent ih _ _ (h r (E hn b (prev a))) (stepD_at hn r a b ha)

end Fock
end

/- Restriction of translated traces and the triangular coordinate change. -/

noncomputable section
namespace Fock
open Critical83 CriticalSymbols CriticalPowers MvPolynomial
open CriticalFields hiding map_sum
variable {n : ℕ}

def delay : Derivation ℂ (Params n) (Params n) :=
  mkDerivation ℂ fun z => (((z.2:ℂ)+1) • X (z.1,z.2+1))

theorem delay_entry (r : ℕ) (a b : Fin n) :
    delay (entry (r,a,b)) = ((r:ℂ)+1) • entry (r+1,a,b) := by
  by_cases t : a.val = 0 ∧ b.val ≠ 0
  · simp only [entry,t.1,t.2,ne_eq,not_false_eq_true,and_self,↓reduceDIte,delay,mkDerivation_X]
  simp only [entry,t,↓reduceDIte,derivation_C]
  simp [jordan]

theorem delay_lin (r : ℕ) (x : lieN n) :
    delay (restrict (lin r x)) = ((r:ℂ)+1) • restrict (lin (r+1) x) := by
  simp only [lin_eq,restrict,map_sum,map_smul,aeval_X,Derivation.map_smul,delay_entry,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

def cpow : ℕ → Fin n → Fin n → Params n
  | 0 => fun a b => if a = b then 1 else 0
  | m+1 => fun a b => ∑ c, entry (0,a,c) * cpow m c b

def ctrace (d : ℕ) : Params n := ∑ a, cpow d a a
def coeffJet (i : Fin (n-1)) (k : ℕ) : Params n := (delay^[k]) (ctrace (i.val+2))

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (hn : 2 ≤ n) (A : Curr n V) (w : V) (T : Module.End ℂ V)
variable (D : SystemData (ops A) w T)
variable (F : V →ₗ[ℂ] P n) (hF : action A w F)

def slSym (k : ℕ) : V →ₗ[ℂ] Params n := restrict.toLinearMap.comp (symb F k)

theorem slEq (k : ℕ) (v : V) : slSym F k v = restrict (symb F k v) := rfl

include hF in
theorem slLower {k : ℕ} {v : V} (h : v ∈ filtration A w k) : slSym F k v = 0 := by
  rw [slEq,symb_lower A w F hF h,map_zero]

include hF in
theorem slAct {k : ℕ} {v : V} (h : v ∈ filtration A w (k+1)) (r : ℕ) (x : lieN n) :
    slSym F (k+1) (A (-1-r) x v) = restrict (lin r x) * slSym F k v := by
  rw [slEq,symb_act A w F hF h,map_mul,slEq]

include hF D in
theorem slTrans {k : ℕ} {v : V} (h : v ∈ filtration A w (k+1)) :
    slSym F k (T v) = delay (slSym F k v) := by
  refine filtered_induction A w (fun k v => slSym F k (T v) = delay (slSym F k v))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · rw [D.dt,map_zero,slEq,symb_vac A w F hF,map_one,Derivation.map_one_eq_zero]
  · intro k; rw [map_zero,map_zero,map_zero]
  · intro k v h
    rw [slLower A w F hF (translation A w T D _ _ h),slLower A w F hF h,map_zero]
  · intro k u v a b; rw [map_add,map_add,map_add,map_add,a,b]
  · intro k c v a; rw [map_smul,map_smul,map_smul,Derivation.map_smul,a]
  intro k v h a r y
  have he : T (A (-1-r) y v) = ((r:ℂ)+1) • A (-1-((r+1:ℕ):ℤ)) y v + A (-1-r) y (T v) := by
    have e := D.trans y (-1-r) v
    rw [show (-1:ℤ)-r-1 = -1-((r+1:ℕ):ℤ) by omega,show -(((-1:ℤ)-r:ℤ):ℂ) = (r:ℂ)+1 by
      push_cast; ring] at e
    exact e
  rw [he,map_add,map_smul,slAct A w F hF h,slAct A w F hF (translation A w T D _ _ h),a,
    slAct A w F hF h,Derivation.leibniz,delay_lin,smul_eq_mul,smul_eq_mul,mul_smul_comm,
    mul_comm (slSym F k v),add_comm]

include hF D in
theorem slPowers (d : ℕ) (a b : Fin n) :
    slSym F d (onVac (Lax hn A T) w d a b) = cpow d a b := by
  induction d generalizing a with
  | zero =>
    by_cases e : a = b
    · simp [onVac,powers,e,slEq,symb_vac A w F hF,cpow]
    simp [onVac,powers,e,cpow]
  | succ d ih =>
    rw [step_vac,map_sum,cpow]
    apply Finset.sum_congr rfl
    intro c _
    have h := space_le A w _ _ (powers_in A w T D hn d c b)
    rw [lash,map_add]
    have e : slSym F (d+1) (unitMode hn A (-1) a c (onVac (Lax hn A T) w d c b)) =
        entry (0,a,c) * cpow d c b := by
      have t := slAct A w F hF h 0 (E hn a c)
      rw [restricted_E,ih] at t
      exact t
    rw [e]
    split <;> first | rw [slLower A w F hF (translation A w T D _ _ h),add_zero] |
      rw [map_zero,add_zero]

include hF D in
theorem slTrace (i : Fin (n-1)) (k : ℕ) :
    (T ^ k) (trState (Lax hn A T) w (i.val+2)) ∈ filtration A w (i.val+2+1) ∧
    slSym F (i.val+2) ((T ^ k) (trState (Lax hn A T) w (i.val+2))) = coeffJet i k := by
  induction k with
  | zero =>
    rw [pow_zero,one_apply_eq_self]
    refine ⟨space_le A w _ _ (trace_bounds A w T D hn (i.val+1)).1,?_⟩
    rw [trState,map_sum,coeffJet,Function.iterate_zero_apply,ctrace]
    exact Finset.sum_congr rfl fun _ _ => slPowers hn A w T D F hF _ _ _
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    refine ⟨translation A w T D _ _ ih.1,?_⟩
    rw [slTrans A w T D F hF ih.1,ih.2,coeffJet,coeffJet,Function.iterate_succ_apply']
end Fock
end

noncomputable section
namespace Fock
open MvPolynomial Critical83 CriticalSymbols
open CriticalFields hiding map_sum

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (A : Curr n V) (w : V) (F : V →ₗ[ℂ] P n) (hF : action A w F)

theorem lin_homogeneous (r : ℕ) (x : lieN n) : (lin r x).IsHomogeneous 1 := by
  rw [lin_eq]
  exact IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    (homogeneousSubmodule (Idx n) ℂ 1).smul_mem _ (isHomogeneous_X _ _)

include hF in
theorem symb_homogeneous {k : ℕ} {v : V} (h : v ∈ filtration A w (k+1)) :
    (symb F k v).IsHomogeneous k := by
  refine filtered_induction A w (fun k v => (symb F k v).IsHomogeneous k) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rw [symb_vac A w F hF]; exact isHomogeneous_one _ _
  · intro k; rw [map_zero]; exact isHomogeneous_zero _ _ _
  · intro k v hv; rw [symb_lower A w F hF hv]; exact isHomogeneous_zero _ _ _
  · intro k u v a b; rw [map_add]; exact a.add b
  · intro k c v a; rw [map_smul]; exact (homogeneousSubmodule _ _ k).smul_mem _ a
  intro k v hv e r x
  rw [symb_act A w F hF hv,mul_comm]
  exact e.mul (lin_homogeneous r x)

include hF in
theorem symb_prod (G : Module.End ℂ V) (hc : ∀ x, preserves (ops A x) G)
    {d : ℕ} (hd : G w ∈ filtration A w (d+1)) {k : ℕ} {v : V}
    (hv : v ∈ filtration A w (k+1)) :
    symb F (d+k) (G v) = symb F d (G w) * symb F k v := by
  refine filtered_induction A w (fun k v => symb F (d+k) (G v) = symb F d (G w) * symb F k v)
    ?_ ?_ ?_ ?_ ?_ ?_ hv
  · rw [symb_vac A w F hF,mul_one,add_zero]
  · intro k; rw [map_zero,map_zero,map_zero,mul_zero]
  · intro k v h
    rw [symb_lower A w F hF (degree_end A w G hc _ hd _ _ h),symb_lower A w F hF h,mul_zero]
  · intro k u v a b; rw [map_add,map_add,map_add,mul_add,a,b]
  · intro k c v a; rw [map_smul,map_smul,map_smul,mul_smul_comm,a]
  intro k v h a r x
  have hx : G (A (-1-r) x v) = A (-1-r) x (G v) := hc _ _ _
  rw [hx,← Nat.add_assoc,symb_act A w F hF (k := d+k) (degree_end A w G hc d hd (k+1) v h),a,
    symb_act A w F hF h,mul_left_comm]

theorem comp_mul {q : R n} {d : ℕ} (h : q.IsHomogeneous d) (p : R n) (k : ℕ) :
    homogeneousComponent k (q*p) = if d ≤ k then q*homogeneousComponent (k-d) p else 0 := by
  rw [← sum_homogeneousComponent p,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  by_cases e : d ≤ k
  · rw [ite_eq_left e]
    apply Finset.sum_congr rfl
    intro j _
    rw [homogeneousComponent_of_mem (h.mul (homogeneousComponent_isHomogeneous j p)),
      homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous j p)]
    split_ifs <;> first | rfl | omega | rw [mul_zero]
  rw [ite_eq_right e]
  exact Finset.sum_eq_zero fun j _ => by
    rw [homogeneousComponent_of_mem (h.mul (homogeneousComponent_isHomogeneous j p)),
      ite_eq_right (by omega)]

variable {U : Type} [Ring U] [Algebra ℂ U] [Module U V] [IsScalarTower ℂ U V]
variable (φ : Params n →ₐ[ℂ] Module.End U V) (hc : ∀ p x, preserves (ops A x) ((φ p).restrictScalars ℂ))

def im (k : ℕ) (q : R n) : Prop :=
  ∃ p, φ p w ∈ filtration A w (k+1) ∧ symb F k (φ p w) = q

theorem im_zero (k : ℕ) : im A w F φ k 0 := by
  refine ⟨0,?_⟩
  rw [map_zero,LinearMap.zero_apply,map_zero]
  exact ⟨Submodule.zero_mem _,rfl⟩

theorem im_add {k : ℕ} {p q : R n} (hp : im A w F φ k p) (hq : im A w F φ k q) :
    im A w F φ k (p+q) := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  refine ⟨a+b,?_⟩
  rw [map_add,LinearMap.add_apply,map_add]
  exact ⟨Submodule.add_mem _ ha hb,rfl⟩

include hF hc in
theorem im_mul {d k : ℕ} {p q : R n} (hp : im A w F φ d p) (hq : im A w F φ k q) :
    im A w F φ (d+k) (p*q) := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  refine ⟨a*b,?_⟩
  rw [map_mul,mul_apply_eq_comp]
  exact ⟨degree_end A w _ (hc a) d ha _ _ hb,symb_prod A w F hF _ (hc a) (d := d) ha hb⟩

variable (θ : Params n →ₐ[ℂ] R n)

include hF hc in
theorem im_poly (hx : ∀ i : Fin (n-1) × ℕ, im A w F φ (i.1.val+2) (θ (X i)))
    (p : Params n) (k : ℕ) : im A w F φ k (homogeneousComponent k (θ p)) := by
  induction p using MvPolynomial.induction_on generalizing k with
  | C c =>
    rw [show θ (C c) = C c from θ.commutes c,homogeneousComponent_of_mem (isHomogeneous_C _ _)]
    split
    · subst k
      refine ⟨algebraMap ℂ (Params n) c,?_⟩
      rw [AlgHom.commutes]
      change c • w ∈ filtration A w 1 ∧ symb F 0 (c • w) = C c
      rw [map_smul,symb_vac A w F hF,C_eq_smul_one]
      exact ⟨Submodule.smul_mem _ _ (vac_mem A w),rfl⟩
    exact im_zero _ _ _ _ _
  | add p q a b => rw [map_add,map_add]; exact im_add _ _ _ _ (a _) (b _)
  | mul_X p i a =>
    have t : (θ (X i)).IsHomogeneous (i.1.val+2) := by
      obtain ⟨q,h,e⟩ := hx i
      rw [← e]; exact symb_homogeneous A w F hF h
    rw [map_mul,mul_comm,comp_mul t]
    split
    · rename_i e
      have h := im_mul A w F hF φ hc (hx i) (a (k-(i.1.val+2)))
      rwa [Nat.add_sub_of_le e] at h
    exact im_zero _ _ _ _ _

end Fock
end

noncomputable section
namespace Fock
open MvPolynomial
variable {n : ℕ}

def prevIdx (a : Fin n) : Fin n := ⟨a.val-1,by omega⟩

theorem cpow_next (d : ℕ) (a b : Fin n) :
    cpow (d+1) a b = ∑ c, entry (0,a,c) * cpow d c b := rfl

theorem cpow_row (d : ℕ) (a b : Fin n) (ha : 0 < a.val) :
    cpow (d+1) a b = cpow d (prevIdx a) b := by
  rw [cpow_next,Finset.sum_eq_single (prevIdx a)]
  · have hv : a.val = (prevIdx a).val + 1 := by dsimp [prevIdx]; omega
    simp [entry,jordan,hv]
  · intro j _ hj
    have hv : a.val ≠ j.val+1 := by intro eq; apply hj; apply Fin.ext; dsimp [prevIdx]; omega
    simp [entry,ha.ne',jordan,hv]
  simp

theorem straight (d : ℕ) (a b : Fin n) (h : d ≤ a.val) :
    cpow d a b = if a.val = d+b.val then 1 else 0 := by
  induction d generalizing a with
  | zero => simp [cpow,Fin.ext_iff]
  | succ d ih =>
    rw [cpow_row d _ _ (by omega),ih _ (by dsimp [prevIdx]; omega)]
    have he : (prevIdx a).val + 1 = a.val := Nat.sub_add_cancel (by omega)
    simp only [show (prevIdx a).val = d+b.val ↔ a.val = (d+1)+b.val by omega]

variable (S : Subalgebra ℂ (Params n)) (i : Fin (n-1))
variable (low : ∀ j : Fin (n-1), j.val < i.val → X (j,0) ∈ S)

include low in
theorem first_mem (a c : Fin n) (ha : a.val = 0) (hc : c.val < i.val+1) :
    entry (0,a,c) ∈ S := by
  by_cases e : c.val = 0
  · simp [entry,e,jordan,ha]
  rw [entry,dite_eq_left (show a.val = 0 ∧ c.val ≠ 0 from ⟨ha,e⟩)]
  exact low _ (by dsimp; omega)

include low in
theorem cpow_bound (d : ℕ) (a b : Fin n) (h : d+b.val < a.val+(i.val+2)) :
    cpow d a b ∈ S := by
  induction d generalizing a with
  | zero => by_cases e : a = b <;> simp [cpow,e]
  | succ d ih =>
    by_cases e : a.val = 0
    · rw [cpow]
      apply Subalgebra.sum_mem
      intro c _
      by_cases z : c.val < i.val+1
      · exact S.mul_mem (first_mem S i low a c e z) (ih c (by omega))
      rw [straight d c b (by omega),ite_eq_right (by omega),mul_zero]
      exact S.zero_mem
    rw [cpow_row d _ _ (by omega)]
    exact ih _ (by dsimp [prevIdx]; omega)

include low in
theorem cpow_lead (d : ℕ) (a b : Fin n) (h : d+b.val = a.val+(i.val+2)) (ha : a.val < d) :
    cpow d a b - X (i,0) ∈ S := by
  induction d generalizing a with
  | zero => omega
  | succ d ih =>
    by_cases e : a.val = 0
    · let j : Fin n := ⟨i.val+1,by omega⟩
      have hj : j.val = i.val+1 := rfl
      have hrow : entry (0,a,j) = X (i,0) := by
        rw [entry,dite_eq_left (show a.val = 0 ∧ j.val ≠ 0 from ⟨e,by omega⟩)]
        congr 2
      have hzero : entry (0,a,j) * cpow d j b = X (i,0) := by
        rw [hrow,straight d j b (by omega),ite_eq_left (by omega),mul_one]
      rw [cpow_next,← Finset.add_sum_erase _ _ (Finset.mem_univ j),hzero,add_sub_cancel_left]
      apply Subalgebra.sum_mem
      intro c hc
      have ne : c ≠ j := (Finset.mem_erase.mp hc).1
      by_cases z : c.val < i.val+1
      · exact S.mul_mem (first_mem S i low a c e z) (cpow_bound S i low d c b (by omega))
      rw [straight d c b (by omega),ite_eq_right (by omega),mul_zero]
      exact S.zero_mem
    rw [cpow_row d _ _ (by omega)]
    exact ih _ (by dsimp [prevIdx]; omega) (by dsimp [prevIdx]; omega)

include low in
theorem recover_X (ht : ctrace (i.val+2) ∈ S) : X (i,0) ∈ S := by
  have h (a : Fin n) : cpow (i.val+2) a a - (if a.val < i.val+2 then X (i,0) else 0) ∈ S := by
    split
    · exact cpow_lead S i low _ a a (by omega) (by assumption)
    rw [straight _ _ _ (by omega),ite_eq_right (by omega),sub_zero]
    exact S.zero_mem
  have g := S.sum_mem (t := Finset.univ) (fun a _ => h a)
  rw [Finset.sum_sub_distrib,← ctrace,← Finset.sum_filter,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ] at g
  let t := Finset.univ.filter fun a : Fin n => a.val < i.val+2
  have hi := i.isLt
  have e : (t.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    ⟨⟨0,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp; omega⟩⟩)
  have q := S.sub_mem ht g
  rw [sub_sub_cancel] at q
  have u := S.smul_mem q (t.card:ℂ)⁻¹
  rwa [inv_smul_smul₀ e] at u

def traceMap : Params n →ₐ[ℂ] Params n := aeval fun z => coeffJet z.1 z.2

theorem range_delay {p : Params n} (h : p ∈ traceMap.range) : delay p ∈ traceMap.range := by
  obtain ⟨q,rfl⟩ := h
  induction q using MvPolynomial.induction_on with
  | C c =>
    change delay (aeval _ _) ∈ _
    rw [aeval_C,MvPolynomial.algebraMap_eq,derivation_C]
    exact Subalgebra.zero_mem _
  | add x y a b => rw [map_add,map_add]; exact Subalgebra.add_mem _ a b
  | mul_X q j ih =>
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    apply Subalgebra.add_mem
    · refine Subalgebra.mul_mem _ ⟨q,rfl⟩ ⟨X (j.1,j.2+1),?_⟩
      change traceMap (X (j.1,j.2+1)) = delay (traceMap (X j))
      rw [traceMap,aeval_X,aeval_X,coeffJet,coeffJet,Function.iterate_succ_apply']
    exact Subalgebra.mul_mem _ ⟨_,rfl⟩ ih

theorem range_X (i : Fin (n-1)) (k : ℕ) : X (i,k) ∈ traceMap.range := by
  induction k with
  | zero =>
    induction i using WellFounded.induction (measure (fun j : Fin (n-1) => j.val)).wf with
    | h i ih =>
      refine recover_X traceMap.range i (fun j hj => ih j hj) ⟨X (i,0),?_⟩
      change traceMap (X (i,0)) = _
      rw [traceMap,aeval_X]; rfl
  | succ k ih =>
    have h := range_delay ih
    rw [delay,mkDerivation_X] at h
    have ne : (k:ℂ)+1 ≠ 0 := by rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (by omega)
    have g := Subalgebra.smul_mem traceMap.range h ((k:ℂ)+1)⁻¹
    rwa [inv_smul_smul₀ ne] at g

theorem trace_surj : Function.Surjective (traceMap (n := n)) := by
  intro p
  change p ∈ traceMap.range
  induction p using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ c
  | add x y a b => exact Subalgebra.add_mem _ a b
  | mul_X q j ih => exact Subalgebra.mul_mem _ ih (range_X j.1 j.2)
end Fock
end

/- Generation of invariant symbols in positive PBW degree. -/

noncomputable section
namespace Fock
open MvPolynomial Critical83 CriticalSymbols CriticalPowers
open CriticalFields hiding map_sum
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (hn : 2 ≤ n) (A : Curr n V) (w : V) (T : Module.End ℂ V)
variable (H : affine A) (D : SystemData (ops A) w T)
variable (F : V →ₗ[ℂ] P n) (hF : action A w F)
variable {U : Type} [Ring U] [Algebra ℂ U] [Module U V] [IsScalarTower ℂ U V]
variable (φ : Params n →ₐ[ℂ] Module.End U V) (hc : ∀ p x, preserves (ops A x) ((φ p).restrictScalars ℂ))
variable (hφ : ∀ (i : Fin (n-1)) (k : ℕ),
    φ (X (i,k)) w = (T ^ k) (trState (Lax hn A T) w (i.val+2)))

def symbolMap : Params n →ₐ[ℂ] R n := aeval fun j => symb F (j.1.val+2) (φ (X j) w)

include D hF hφ in
theorem restricted_map : restrict.comp (symbolMap w F φ) = traceMap := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,k⟩
  rw [AlgHom.comp_apply,symbolMap,traceMap,aeval_X,aeval_X,hφ]
  exact (slTrace hn A w T D F hF i k).2

include D hF hc hφ in
theorem components_lift (p : Params n) (k : ℕ) :
    im A w F φ k (homogeneousComponent k (symbolMap w F φ p)) := by
  apply im_poly A w F hF φ hc
  rintro ⟨i,r⟩
  rw [symbolMap,aeval_X]
  refine ⟨X (i,r),?_,rfl⟩
  rw [hφ]
  exact (slTrace hn A w T D F hF i r).1

include D hF hc hφ in
theorem annihilates (p : Params n) (δ : Derivation ℂ (R n) (R n))
    (h : ∀ k q, φ q w ∈ filtration A w (k+1) → δ (symb F k (φ q w)) = 0) :
    δ (symbolMap w F φ p) = 0 := by
  rw [← sum_homogeneousComponent (symbolMap w F φ p),map_sum]
  apply Finset.sum_eq_zero
  intro k _
  obtain ⟨q,hq,eq⟩ := components_lift hn A w T D F hF φ hc hφ p k
  rw [← eq]
  exact h _ _ hq

include H D hF hc hφ in
theorem generate_symbols : high_invariants A w (fun p v => φ p v) := by
  intro k _ v hv h0 h1
  obtain ⟨p,hp⟩ := trace_surj (restrict (symb F k v))
  have e : symb F k v - symbolMap w F φ p = 0 := by
    apply detect hn
    · intro r x
      rw [map_sub,← symb_adj hn A w F hF H D.vac r x hv,
        symb_lower A w F hF (all_modes hn A w H D.vac h0 h1 r x)]
      apply sub_eq_zero.mpr
      symm
      apply annihilates hn A w T D F hF φ hc hφ
      intro j q hq
      have h : A (r:ℤ) x (φ q w) = 0 := by
        change ops A x r ((φ q).restrictScalars ℂ w) = 0
        rw [← hc q x _ _,D.vac _ _ (by omega),map_zero]
      rw [← symb_adj hn A w F hF H D.vac r x hq,h,map_zero]
    · intro r
      rw [map_sub,symb_center A w F hF r hv]
      apply sub_eq_zero.mpr
      symm
      apply annihilates hn A w T D F hF φ hc hφ
      exact fun _ _ hq => symb_center A w F hF _ hq
    rw [map_sub,← AlgHom.comp_apply,restricted_map hn A w T D F hF φ hφ,hp,sub_self]
  obtain ⟨q,hq,eq⟩ := components_lift hn A w T D F hF φ hc hφ p k
  rw [← sub_eq_zero.mp e,homogeneousComponent_eq_self (symb_homogeneous A w F hF hv)] at eq
  refine ⟨q,(pbw hn A w F hF H (Submodule.sub_mem _ hv hq)).mp ?_⟩
  rw [map_sub,eq,sub_self]

end Fock
end

/- Lifting algebraic independence and freeness through the filtration. -/

noncomputable section
namespace Fock
open MvPolynomial Critical83 CriticalSymbols
open CriticalFields hiding map_sum
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
variable (hn : 2 ≤ n) (A : Curr n V) (w : V) (F : V →ₗ[ℂ] P n) (hF : action A w F)
variable (G : W →+ V) (L : W →+ R n)

def cut (k : ℕ) : Set W := { u | ∀ j, k ≤ j → homogeneousComponent j (L u) = 0 }

def pureAt (k : ℕ) (u : W) : Prop :=
  G u ∈ filtration A w (k+1) ∧ symb F k (G u) = L u

def pieces (u : W) : Prop :=
  ∀ k, ∃ q, pureAt A w F G L k q ∧ L q = homogeneousComponent k (L u)

theorem cut_zero (h : Function.Injective L) (u : W) (hu : u ∈ cut L 0) : u = 0 := by
  apply h
  rw [map_zero,← sum_homogeneousComponent (L u)]
  exact Finset.sum_eq_zero fun k _ => hu k (Nat.zero_le _)

theorem cut_ex (u : W) : ∃ k, u ∈ cut L k :=
  ⟨(L u).totalDegree+1,fun _ e => homogeneousComponent_eq_zero _ _ e⟩

theorem pure_zero (k : ℕ) : pureAt A w F G L k 0 := by
  unfold pureAt
  rw [map_zero,map_zero,map_zero]
  exact ⟨Submodule.zero_mem _,rfl⟩

theorem pieces_add (u v : W) (hu : pieces A w F G L u) (hv : pieces A w F G L v) :
    pieces A w F G L (u+v) := by
  intro k
  obtain ⟨a,⟨ha,ea⟩,sa⟩ := hu k
  obtain ⟨b,⟨hb,eb⟩,sb⟩ := hv k
  refine ⟨a+b,?_⟩
  unfold pureAt
  simp only [map_add,ea,eb,sa,sb]
  exact ⟨⟨Submodule.add_mem _ ha hb,True.intro⟩,True.intro⟩

include hF in
theorem pieces_one {u : W} {k : ℕ} (hu : pureAt A w F G L k u) :
    pieces A w F G L u := by
  have h := symb_homogeneous A w F hF hu.1
  rw [hu.2] at h
  intro j
  rw [homogeneousComponent_of_mem h]
  split
  · subst j; exact ⟨u,hu,rfl⟩
  exact ⟨0,pure_zero _ _ _ _ _ _,map_zero _⟩

variable (hin : Function.Injective L) (hp : ∀ u, pieces A w F G L u)

include hp hin hF in
theorem read_top {k : ℕ} {u : W} (hu : u ∈ cut L (k+1)) :
    G u ∈ filtration A w (k+1) ∧ symb F k (G u) = homogeneousComponent k (L u) := by
  have t (k : ℕ) (v : W) (h : v ∈ cut L (k+1)) : ∃ q, pureAt A w F G L k q ∧
      L q = homogeneousComponent k (L v) ∧ v-q ∈ cut L k := by
    obtain ⟨q,hq,e⟩ := hp v k
    refine ⟨q,hq,e,?_⟩
    intro i hi
    rw [map_sub,map_sub,e,homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous k (L v))]
    split
    · subst i; rw [sub_self]
    rw [h i (by omega),sub_zero]
  have b (d : ℕ) (v : W) (h : v ∈ cut L d) : G v ∈ filtration A w d := by
    induction d generalizing v with
    | zero => rw [cut_zero L hin _ h,map_zero]; exact Submodule.zero_mem _
    | succ d ih =>
      obtain ⟨q,hq,_,e⟩ := t d v h
      have ht := Submodule.add_mem _ (filmono A w (Nat.le_succ d) (ih _ e)) hq.1
      rwa [map_sub,sub_add_cancel] at ht
  refine ⟨b _ _ hu,?_⟩
  obtain ⟨q,hq,e,s⟩ := t k u hu
  have he := symb_lower A w F hF (b _ _ s)
  rw [map_sub,map_sub,hq.2,e,sub_eq_zero] at he
  exact he

include hp hin hF in
theorem cut_reflect (k : ℕ) (u : W) (hu : u ∈ cut L (k+1)) (h : G u ∈ filtration A w k) :
    u ∈ cut L k := by
  intro j hj
  rcases hj.eq_or_lt with rfl|e
  · rw [← (read_top A w F hF G L hin hp hu).2,symb_lower A w F hF h]
  exact hu _ e

include hp hin hF in
theorem lift_inj : Function.Injective G := by
  have e (v : W) (h : G v = 0) : v = 0 := by
    obtain ⟨k,hk⟩ := cut_ex L v
    induction k with
    | zero => exact cut_zero L hin _ hk
    | succ k ih => exact ih (cut_reflect A w F hF G L hin hp _ _ hk (by rw [h]; exact Submodule.zero_mem _))
  intro u v h
  exact sub_eq_zero.mp (e (u-v) (by rw [map_sub,h,sub_self]))

include hn hF hp in
theorem lift_gen (H : affine A)
    (gen : ∀ k v, v ∈ filtration A w (k+1) → ∃ u, L u = symb F k v)
    (k : ℕ) (v : V) (h : v ∈ filtration A w (k+1)) :
    ∃ u, v - G u ∈ filtration A w k := by
  obtain ⟨u,e⟩ := gen k v h
  obtain ⟨q,⟨hq,a⟩,b⟩ := hp u k
  refine ⟨q,(pbw hn A w F hF H (Submodule.sub_mem _ h hq)).mp ?_⟩
  rw [map_sub,a,b,e,homogeneousComponent_eq_self (symb_homogeneous A w F hF h),sub_self]

end Fock
end

noncomputable section
namespace Fock
open MvPolynomial
variable {n : ℕ}

def earlier (i : Fin (n-1)) : Subalgebra ℂ (Params n) :=
  Algebra.adjoin ℂ (X '' {z : Fin (n-1) × ℕ | z.1.val < i.val})

theorem dt_earlier (i : Fin (n-1)) {p : Params n} (h : p ∈ earlier i) :
    delay p ∈ earlier i := by
  unfold earlier at *
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨j,k⟩,hj,rfl⟩ := hx
    rw [delay,mkDerivation_X]
    have ht : X (j,k+1) ∈ earlier i := Algebra.subset_adjoin ⟨(j,k+1),hj,rfl⟩
    exact (earlier i).smul_mem ht _
  | algebraMap c =>
    rw [MvPolynomial.algebraMap_eq,derivation_C]; exact Subalgebra.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Subalgebra.add_mem _ a b
  | mul _ _ hx hy a b =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx b) (Subalgebra.mul_mem _ hy a)

theorem triangular (i : Fin (n-1)) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ coeffJet i k - c • X (i,k) ∈ earlier i := by
  induction k with
  | zero =>
    have low (j : Fin (n-1)) (h : j.val < i.val) : X (j,0) ∈ earlier i :=
      Algebra.subset_adjoin ⟨(j,0),h,rfl⟩
    have h (a : Fin n) : cpow (i.val+2) a a - (if a.val < i.val+2 then X (i,0) else 0) ∈ earlier i := by
      split
      · exact cpow_lead _ i low _ a a (by omega) (by assumption)
      rw [straight _ _ _ (by omega),ite_eq_right (by omega),sub_zero]
      exact Subalgebra.zero_mem _
    have g := (earlier i).sum_mem (t := Finset.univ) (fun a _ => h a)
    rw [Finset.sum_sub_distrib,← ctrace,← Finset.sum_filter,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ] at g
    have hi := i.isLt
    refine ⟨_,?_,g⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      ⟨⟨0,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp; omega⟩⟩)
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih
    have he := dt_earlier i h
    have ne : (k:ℂ)+1 ≠ 0 := by rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (by omega)
    refine ⟨c*((k:ℂ)+1),mul_ne_zero hc ne,?_⟩
    rw [map_sub,Derivation.map_smul,show delay (X (i,k)) = ((k:ℂ)+1) • X (i,k+1) from
      mkDerivation_X ℂ _ (i,k),← mul_smul] at he
    rw [coeffJet,Function.iterate_succ_apply']
    exact he

theorem same_earlier (i : Fin (n-1)) (f g : Fin (n-1) × ℕ → Params n)
    (h : ∀ j : Fin (n-1) × ℕ, j.1.val < i.val → f j = g j)
    {p : Params n} (hp : p ∈ earlier i) : aeval f p = aeval g p := by
  unfold earlier at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    rw [aeval_X,aeval_X,h _ hj]
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes]
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | mul _ _ _ _ a b => rw [map_mul,map_mul,a,b]

theorem inverse_exists (m : ℕ) : ∃ f : Fin (n-1) × ℕ → Params n,
    ∀ i : Fin (n-1), i.val < m → ∀ k : ℕ, aeval f (coeffJet i k) = X (i,k) := by
  induction m with
  | zero => exact ⟨0,fun i h => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih
    choose c hc ht using (triangular (n := n))
    let q (i : Fin (n-1)) (k : ℕ) := coeffJet i k - c i k • X (i,k)
    let g : Fin (n-1) × ℕ → Params n := fun z =>
      if z.1.val = m then (c z.1 z.2)⁻¹ • (X z - aeval f (q z.1 z.2)) else f z
    refine ⟨g,?_⟩
    intro i hi k
    have e : aeval g (q i k) = aeval f (q i k) := by
      apply same_earlier i _ _ _ (ht i k)
      intro j hj
      exact ite_eq_right (by omega)
    have u : aeval g (coeffJet i k) = aeval f (q i k) + c i k • g (i,k) := by
      rw [← e]
      unfold q
      rw [map_sub,map_smul,aeval_X,sub_add_cancel]
    rw [u]
    by_cases ei : i.val = m
    · rw [show g (i,k) = (c i k)⁻¹ • (X (i,k) - aeval f (q i k)) from ite_eq_left ei,
        smul_inv_smul₀ (hc i k),add_sub_cancel]
    rw [show g (i,k) = f (i,k) from ite_eq_right ei]
    unfold q
    rw [map_sub,map_smul,aeval_X,sub_add_cancel,hf _ (by omega)]

set_option maxHeartbeats 1200000 in
theorem trace_inj : Function.Injective (traceMap (n := n)) := by
  obtain ⟨f,hf⟩ := inverse_exists (n := n) (n-1)
  have e : (aeval f).comp traceMap = AlgHom.id ℂ (Params n) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,k⟩
    rw [AlgHom.comp_apply,traceMap,aeval_X]
    exact hf i i.isLt k
  have h (p : Params n) : aeval f (traceMap p) = p := DFunLike.congr_fun e p
  intro p q eq
  exact (h p).symm.trans ((congrArg (aeval f) eq).trans (h q))

end Fock
end

noncomputable section
namespace Fock
open MvPolynomial Critical83 CriticalSymbols CriticalPowers
open CriticalFields hiding map_sum
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
variable (hn : 2 ≤ n) (A : Curr n V) (w : V) (T : Module.End ℂ V)
variable (H : affine A) (D : SystemData (ops A) w T)
variable (F : V →ₗ[ℂ] P n) (hF : action A w F)
variable {U : Type} [Ring U] [Algebra ℂ U] [Module U V] [IsScalarTower ℂ U V]
variable (φ : Params n →ₐ[ℂ] Module.End U V) (hc : ∀ p x, preserves (ops A x) ((φ p).restrictScalars ℂ))
variable (hφ : ∀ (i : Fin (n-1)) (k : ℕ),
    φ (X (i,k)) w = (T ^ k) (trState (Lax hn A T) w (i.val+2)))

include D hF hφ in
theorem symbol_inj : Function.Injective (symbolMap w F φ) := by
  intro a b h
  apply trace_inj
  rw [← restricted_map hn A w T D F hF φ hφ,AlgHom.comp_apply,AlgHom.comp_apply,h]

variable [Module (Params n) W] (G : W →+ V) (L : W →+ R n)
variable (g : ∀ p u, G (p • u) = φ p (G u)) (l : ∀ p u, L (p • u) = symbolMap w F φ p * L u)

include D hF hφ hc g l in
theorem pieces_smul {u : W} {d : ℕ} (hu : pureAt A w F G L d u) (p : Params n) :
    pieces A w F G L (p • u) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    apply pieces_one A w F hF G L (k := d)
    unfold pureAt
    rw [g,l,show C c = algebraMap ℂ (Params n) c from rfl,AlgHom.commutes,AlgHom.commutes,
      ← Algebra.smul_def]
    change c • G u ∈ filtration A w (d+1) ∧ symb F d (c • G u) = c • L u
    rw [map_smul,hu.2]
    exact ⟨Submodule.smul_mem _ _ hu.1,rfl⟩
  | add p q a b => rw [add_smul]; exact pieces_add A w F G L _ _ a b
  | mul_X p i a =>
    obtain ⟨i,r⟩ := i
    have h : φ (X (i,r)) w ∈ filtration A w (i.val+2+1) := by
      rw [hφ]; exact (slTrace hn A w T D F hF i r).1
    have eq : symbolMap w F φ (X (i,r)) = symb F (i.val+2) (φ (X (i,r)) w) := by
      rw [symbolMap,aeval_X]
    intro k
    rw [mul_comm,mul_smul,l,eq,comp_mul (symb_homogeneous A w F hF h)]
    split
    · rename_i he
      obtain ⟨q,⟨hq,b⟩,e⟩ := a (k-(i.val+2))
      refine ⟨(X (i,r) : Params n) • q,?_,?_⟩
      · have hq' : pureAt A w F G L (i.val+2+(k-(i.val+2))) ((X (i,r) : Params n) • q) := by
          unfold pureAt
          rw [g,l,eq,← b]
          exact ⟨degree_end A w _ (hc (X (i,r))) (i.val+2) h _ _ hq,
            symb_prod A w F hF _ (hc (X (i,r))) (d := i.val+2) h hq⟩
        rwa [Nat.add_sub_of_le he] at hq'
      rw [l,eq,e]
    exact ⟨0,pure_zero _ _ _ _ _ _,map_zero _⟩

def times (v : V) : Params n →+ V where
  toFun p := φ p v
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

include hF hc D hφ in
theorem phi_inj : Function.Injective φ := by
  let L := (symbolMap w F φ).toLinearMap.toAddMonoidHom
  let G := times φ w
  have h : Function.Injective L := symbol_inj hn A w T D F hF φ hφ
  have a (p u) : G (p • u) = φ p (G u) := by
    change φ (p*u) w = φ p (φ u w)
    rw [map_mul,mul_apply_eq_comp]
  have b (p u) : L (p • u) = symbolMap w F φ p * L u := map_mul (symbolMap w F φ) p u
  have t : pureAt A w F G L 0 1 := by
    change φ 1 w ∈ filtration A w 1 ∧ symb F 0 (φ 1 w) = symbolMap w F φ 1
    rw [map_one φ,one_apply_eq_self,symb_vac A w F hF,map_one]
    exact ⟨vac_mem A w,rfl⟩
  have hp (p : Params n) : pieces A w F G L p := by
    have e := pieces_smul hn A w T D F hF φ hc hφ G L a b t p
    rwa [smul_eq_mul,mul_one] at e
  intro x y he
  exact lift_inj A w F hF G L h hp (DFunLike.congr_fun he w)

variable {I : Type}
def liftFamily (v : I → V) : (I →₀ Params n) →+ V :=
  Finsupp.liftAddHom (fun i => times φ (v i))

theorem lift_single (v : I → V) (i : I) (p : Params n) :
    liftFamily φ v (Finsupp.single i p) = φ p (v i) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem lift_action (v : I → V) (p : Params n) (u : I →₀ Params n) :
    liftFamily φ v (p • u) = φ p (liftFamily φ v u) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [smul_zero,map_zero,map_zero]
  | add x y a b => rw [smul_add,map_add,map_add,map_add,a,b]
  | single i r => rw [Finsupp.smul_single,lift_single,lift_single,smul_eq_mul,map_mul,mul_apply_eq_comp]

def gradedFamily (θ : Params n →ₐ[ℂ] R n) (v : I → R n) : (I →₀ Params n) →+ R n :=
  Finsupp.liftAddHom (fun i => {
    toFun := fun p => θ p * v i
    map_zero' := by rw [map_zero,zero_mul]
    map_add' := by intro p q; rw [map_add,add_mul] })

theorem graded_single (θ : Params n →ₐ[ℂ] R n) (v : I → R n) (i : I) (p : Params n) :
    gradedFamily θ v (Finsupp.single i p) = θ p * v i :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem graded_action (θ : Params n →ₐ[ℂ] R n) (v : I → R n) (p : Params n) (u : I →₀ Params n) :
    gradedFamily θ v (p • u) = θ p * gradedFamily θ v u := by
  induction u using Finsupp.induction_linear with
  | zero => rw [smul_zero,map_zero,mul_zero]
  | add x y a b => rw [smul_add,map_add,map_add,mul_add,a,b]
  | single i r => rw [Finsupp.smul_single,graded_single,graded_single,smul_eq_mul,map_mul,mul_assoc]

def freeGraded (θ : Params n →ₐ[ℂ] R n) : Prop :=
  ∃ (I : Type) (_ : I) (v : I → V) (d : I → ℕ),
    (∀ i, v i ∈ filtration A w (d i + 1)) ∧
    let L := gradedFamily θ (fun i => symb F (d i) (v i))
    Function.Injective L ∧ ∀ k v, v ∈ filtration A w (k+1) → ∃ u, L u = symb F k v

include H hF hc D hφ in
theorem lift_basis (hb : freeGraded A w F (symbolMap w F φ)) :
    symbols A w (fun p v => φ p v) := by
  obtain ⟨I,i₀,v,d,hv,hin,gen⟩ := hb
  let b := fun i => symb F (d i) (v i)
  let L := gradedFamily (symbolMap w F φ) b
  let G := liftFamily φ v
  have hp (u) : pieces A w F G L u := by
    induction u using Finsupp.induction_linear with
    | zero => exact pieces_one A w F hF G L (pure_zero _ _ _ _ _ 0)
    | add x y a c => exact pieces_add _ _ _ _ _ _ _ a c
    | single i p =>
      have hi : pureAt A w F G L (d i) (Finsupp.single i 1) := by
        unfold pureAt G L
        rw [lift_single,graded_single,map_one φ,one_apply_eq_self,map_one,one_mul]
        exact ⟨hv i,rfl⟩
      have e := pieces_smul hn A w T D F hF φ hc hφ G L (lift_action _ _) (graded_action _ _) hi p
      rwa [Finsupp.smul_single,smul_eq_mul,mul_one] at e
  exact ⟨I,i₀,G,cut L,lift_action _ _,cut_zero L hin,cut_ex L,
    cut_reflect A w F hF G L hin hp,lift_gen hn A w F hF G L hp H gen⟩
end Fock
end

noncomputable section
namespace Fock
open MvPolynomial Critical83 CriticalSymbols
variable {n : ℕ} (hn : 2 ≤ n)

def project : R n →ₐ[ℂ] R n := aeval fun z => lin z.1 (E hn z.2.1 z.2.2)
theorem project_X (r : ℕ) (a b : Fin n) :
    project hn (X (r,a,b)) = lin r (E hn a b) := by rw [project,aeval_X]

theorem project_lin (r : ℕ) (x : lieN n) : project hn (lin r x) = lin r x := by
  have e := congrArg (lin r) (expandE hn x)
  simp only [map_sum,map_smul] at e
  rw [lin_eq]
  simp only [map_sum,map_smul,project_X]
  exact e

theorem project_twice (p : R n) : project hn (project hn p) = project hn p := by
  have h : (project hn).comp (project hn) = project hn := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,a,b⟩
    rw [AlgHom.comp_apply,project_X,project_lin]
  exact DFunLike.congr_fun h p

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (A : Curr n V) (w : V) (F : V →ₗ[ℂ] P n) (hF : action A w F)

include hF in
theorem project_symb {k : ℕ} {v : V} (hv : v ∈ filtration A w (k+1)) :
    project hn (symb F k v) = symb F k v := by
  refine filtered_induction A w (fun k v => project hn (symb F k v) = symb F k v)
    ?_ ?_ ?_ ?_ ?_ ?_ hv
  · rw [symb_vac A w F hF,map_one]
  · intro k; rw [map_zero,map_zero]
  · intro k v h; rw [symb_lower A w F hF h,map_zero]
  · intro k u v a b; rw [map_add,map_add,a,b]
  · intro k c v a; rw [map_smul,map_smul,a]
  intro k v h a r x
  rw [symb_act A w F hF h,map_mul,project_lin,a]

include hF in
theorem lift_component (p : R n) (k : ℕ) :
    ∃ v, v ∈ filtration A w (k+1) ∧ symb F k v = project hn (homogeneousComponent k p) := by
  induction p using MvPolynomial.induction_on generalizing k with
  | C c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_C _ _)]
    split
    · subst k
      refine ⟨c • w,Submodule.smul_mem _ _ (vac_mem A w),?_⟩
      rw [map_smul,symb_vac A w F hF,C_eq_smul_one,map_smul,map_one]
    rw [map_zero]
    exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add p q a b =>
    obtain ⟨u,hu,eu⟩ := a k
    obtain ⟨v,hv,ev⟩ := b k
    exact ⟨u+v,Submodule.add_mem _ hu hv,by rw [map_add,map_add,map_add,eu,ev]⟩
  | mul_X p i a =>
    obtain ⟨r,b,c⟩ := i
    rw [mul_comm,comp_mul (isHomogeneous_X _ _)]
    cases k with
    | zero =>
      rw [ite_eq_right (by omega),map_zero]
      exact ⟨0,Submodule.zero_mem _,map_zero _⟩
    | succ k =>
      obtain ⟨v,hv,e⟩ := a k
      refine ⟨_,raise A w hv r (E hn b c),?_⟩
      rw [symb_act A w F hF hv,e,ite_eq_left (by omega),Nat.add_sub_cancel,
        map_mul,project_X]

include hF in
theorem onto_symb {p : R n} {k : ℕ} (hp : p.IsHomogeneous k) (h : project hn p = p) :
    ∃ v, v ∈ filtration A w (k+1) ∧ symb F k v = p := by
  have e := lift_component hn A w F hF p k
  rwa [homogeneousComponent_eq_self hp,h] at e
end Fock
end

noncomputable section
namespace Fock
open Critical83 CriticalPowers CriticalSymbols
open CriticalFields hiding map_sum

set_option maxHeartbeats 4000000 in
theorem high :
∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
∀ (A : Curr n V) (T : Module.End ℂ V),
  (∀ i x v, A i x v = mode i x • v) →
  affine A → SystemData (ops A) vac T →
  ∀ φ : MvPolynomial (Fin (n - 1) × ℕ) ℂ →ₐ[ℂ] Module.End U V,
    (∀ (i : Fin (n-1)) (k : ℕ),
      φ (MvPolynomial.X (i,k)) vac = (T ^ k) (trState (Lax hn2 A T) vac (i.val+2))) →
    high_invariants A vac (fun p v => φ p v) := by
  intro n hn g FA ιF rel U πU mode Iplus V vac A T ha H D φ hφ
  obtain ⟨F,hF⟩ := vacuum_action n hn A ha
  refine generate_symbols hn A vac T H D F hF φ ?_ hφ
  intro p x i v
  change φ p (A i x v) = A i x (φ p v)
  rw [ha,ha,map_smul]

def basisOnly : Prop :=
∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
∀ (A : Curr n V) (T : Module.End ℂ V),
  (∀ i x v, A i x v = mode i x • v) →
  affine A → SystemData (ops A) vac T →
  ∀ φ : MvPolynomial (Fin (n - 1) × ℕ) ℂ →ₐ[ℂ] Module.End U V,
    (∀ (i : Fin (n-1)) (k : ℕ),
      φ (MvPolynomial.X (i,k)) vac = (T ^ k) (trState (Lax hn2 A T) vac (i.val+2))) →
    symbols A vac (fun p v => φ p v)

set_option maxHeartbeats 4000000 in
theorem combine (h : basisOnly) : remaining := by
  intro n hn g FA ιF rel U πU mode Iplus V vac A T ha H D φ hφ
  exact ⟨high n hn A T ha H D φ hφ, h n hn A T ha H D φ hφ⟩

end Fock
end

noncomputable section
namespace Fock
open MvPolynomial Critical83 CriticalSymbols CriticalPowers
open CriticalFields hiding map_sum
variable {n : ℕ} (hn : 2 ≤ n)

def constantTrace (p : R n) : Prop :=
  (∀ i x, adj hn i x p = 0) ∧ ∀ i, centerD i p = 0

def coords (θ : Params n →ₐ[ℂ] R n) : Prop :=
  Function.Injective θ ∧ ∀ q, constantTrace hn q ↔ ∃ p, θ p = q

def homogeneousBasis (θ : Params n →ₐ[ℂ] R n) : Prop :=
  ∃ (I : Type) (_ : I) (b : I → R n) (d : I → ℕ),
    (∀ i, (b i).IsHomogeneous (d i) ∧ project hn (b i) = b i) ∧
    Function.Injective (gradedFamily θ b) ∧ ∀ p, ∃ u, gradedFamily θ b u = project hn p

def arcFree : Prop :=
  ∀ n (hn : 2 ≤ n) (θ : Params n →ₐ[ℂ] R n), coords hn θ → homogeneousBasis hn θ

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (A : Curr n V) (w : V) (T : Module.End ℂ V)
variable (H : affine A) (D : SystemData (ops A) w T)
variable (F : V →ₗ[ℂ] P n) (hF : action A w F)
variable {U : Type} [Ring U] [Algebra ℂ U] [Module U V] [IsScalarTower ℂ U V]
variable (φ : Params n →ₐ[ℂ] Module.End U V) (hc : ∀ p x, preserves (ops A x) ((φ p).restrictScalars ℂ))
variable (hφ : ∀ (i : Fin (n-1)) (k : ℕ),
    φ (X (i,k)) w = (T ^ k) (trState (Lax hn A T) w (i.val+2)))

include H D hF hc hφ in
theorem trace_coords : coords hn (symbolMap w F φ) := by
  have spec (p : Params n) : constantTrace hn (symbolMap w F φ p) := by
    constructor
    · intro r x
      apply annihilates hn A w T D F hF φ hc hφ
      intro j q hq
      have h : A (r:ℤ) x (φ q w) = 0 := by
        change ops A x r ((φ q).restrictScalars ℂ w) = 0
        rw [← hc q x _ _,D.vac _ _ (by omega),map_zero]
      rw [← symb_adj hn A w F hF H D.vac r x hq,h,map_zero]
    intro r
    apply annihilates hn A w T D F hF φ hc hφ
    exact fun _ _ hq => symb_center A w F hF _ hq
  refine ⟨symbol_inj hn A w T D F hF φ hφ,?_⟩
  intro q
  constructor
  · intro h
    obtain ⟨p,hp⟩ := trace_surj (restrict q)
    refine ⟨p,sub_eq_zero.mp (detect hn ?_ ?_ ?_)⟩
    · intro r x; rw [map_sub,(spec p).1,h.1,sub_zero]
    · intro r; rw [map_sub,(spec p).2,h.2,sub_zero]
    rw [map_sub,← AlgHom.comp_apply,restricted_map hn A w T D F hF φ hφ,hp,sub_self]
  rintro ⟨p,rfl⟩
  exact spec p

include hF in
theorem realizeBasis (θ : Params n →ₐ[ℂ] R n) (cert : homogeneousBasis hn θ) :
    freeGraded A w F θ := by
  obtain ⟨I,i₀,b,d,hb,hin,gen⟩ := cert
  choose v hv eq using fun i => onto_symb hn A w F hF (hb i).1 (hb i).2
  have e : (fun i => symb F (d i) (v i)) = b := funext eq
  refine ⟨I,i₀,v,d,hv,?_⟩
  rw [e]
  refine ⟨hin,?_⟩
  intro k u hu
  obtain ⟨p,hp⟩ := gen (symb F k u)
  exact ⟨p,hp.trans (project_symb hn A w F hF hu)⟩

set_option maxHeartbeats 3600000 in
theorem of_arcs (cert : arcFree) : remaining := by
  apply combine
  intro n hn g FA ιF rel U πU mode Iplus V vac A T ha H D φ hφ
  obtain ⟨F,hF⟩ := vacuum_action n hn A ha
  have hc : ∀ p x, preserves (ops A x) ((φ p).restrictScalars ℂ) := by
    intro p x i v
    change φ p (A i x v) = A i x (φ p v)
    rw [ha,ha,map_smul]
  exact lift_basis hn A vac T H D F hF φ hc hφ
    (realizeBasis hn A vac F hF _ (cert n hn _ (trace_coords hn A vac T H D F hF φ hc hφ)))
end Fock
end
