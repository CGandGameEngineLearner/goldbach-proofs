import Mathlib
namespace BBuild
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
abbrev ix (n : ℕ) := Fin (2*n)
def p (n : ℕ) : ix n ≃ ix n where
  toFun i := if h : i.val+1 < n then ⟨2*n-1-i.val,by omega⟩ else ⟨i.val+1-n,by omega⟩
  invFun j := if h : j.val ≤ n then ⟨j.val+n-1,by omega⟩ else ⟨2*n-1-j.val,by omega⟩
  left_inv := by
    intro i
    by_cases h : i.val+1<n
    · simp only [dif_pos h];ext;split_ifs <;> simp only at * <;> omega
    simp only [dif_neg h];ext;split_ifs <;> simp only at * <;> omega
  right_inv := by
    intro i
    by_cases h : i.val≤n
    · simp only [dif_pos h];ext;split_ifs <;> simp only at * <;> omega
    simp only [dif_neg h];ext;split_ifs <;> simp only at * <;> omega

def sg (F : Type) [Field F] (n : ℕ) (i : ix n) : F := (-1:F)^(n-i.val-2)
lemma sg2 (F : Type) [Field F] (n : ℕ) (i : ix n) : sg F n i * sg F n i = 1 := by
  unfold sg;rw [← mul_pow];simp
noncomputable def T (n : ℕ) (t : F) := Finset.univ.filter (fun i : ix n =>
  i.val + 1 < n ∨ (i.val+1 = 2*n ∧ t=0))
lemma card (hn : 2 ≤ n) (t : F) : (T n t).card = if t=0 then n else n-1 := by
  let e : Fin (n-1) ↪ ix n := ⟨fun i => ⟨i.val,by omega⟩,by intro i j h;exact Fin.ext (congrArg (fun t : ix n => t.val) h)⟩
  let u : ix n := ⟨2*n-1,by omega⟩
  let A := Finset.univ.map e
  have mem (i : ix n) : i ∈ A ↔ i.val+1<n := by
    simp only [A,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩; change j.val+1<n;omega
    intro h;exact ⟨⟨i.val,by omega⟩,rfl⟩
  have c : A.card = n-1 := by simp [A]
  split
  · next h =>
    have e : T n t = insert u A := by
      ext i
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem,h, and_true,Fin.ext_iff,u]
      omega
    rw [e,Finset.card_insert_of_notMem (by rw [mem];unfold u;simp;omega),c];omega
  · next h =>
    have e : T n t = A := by ext i;simp [T,h,mem]
    rw [e,c]
def apply2 (a b c d : F) (x : ix n → F) (i : ix n) : F :=
  if h : i.val+1<n then a*x i + b*x ⟨n+i.val,by omega⟩
  else if h : n ≤ i.val ∧ i.val+1<2*n then c*x ⟨i.val-n,by omega⟩ + d*x i
  else x i

def lin (n : ℕ) (a b c d : F) : Module.End F (ix n → F) where
  toFun := apply2 a b c d
  map_add' := by intro x y;funext i;simp only [apply2,Pi.add_apply];split_ifs <;> ring
  map_smul' := by intro r x;funext i;simp only [apply2,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];split_ifs <;> ring

noncomputable def H (n : ℕ) (t : F) := LinearMap.toMatrix' (lin n (1+t) t (-1) 1)
noncomputable def L (n : ℕ) (t : F) := LinearMap.toMatrix' (lin n (1+2*t) (1+2*t) t (1+t))

def split (n : ℕ) : Fin n ⊕ Fin n ≃ ix n where
  toFun := Sum.elim (fun i => ⟨i.val,by omega⟩) (fun i => ⟨n+i.val,by omega⟩)
  invFun i := if h : i.val<n then Sum.inl ⟨i.val,h⟩ else Sum.inr ⟨i.val-n,by omega⟩
  left_inv := by
    rintro (i|i)
    · simp [i.isLt]
    simp
  right_inv := by intro i;ext;dsimp;split_ifs <;> simp <;> omega

lemma dual (t : F) (ht : t=0 ∨ t= -1) (n : ℕ) :
    (H n t).transpose * L n t = 1 := by
  have pair (x y : ix n → F) : (H n t).mulVec x ⬝ᵥ (L n t).mulVec y = x ⬝ᵥ y := by
    rw [H,L,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    unfold dotProduct
    rw [← Equiv.sum_comp (split n),← Equiv.sum_comp (split n) (fun i => x i*y i),
      Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [lin,LinearMap.coe_mk,AddHom.coe_mk,split,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,apply2]
    by_cases h : i.val+1<n
    · simp only [dif_pos h,dif_neg (show ¬n+i.val+1<n by omega),dif_pos (show n ≤ n+i.val ∧ n+i.val+1<2*n by omega), Nat.add_sub_cancel_left]
      rcases ht with rfl|rfl <;> ring
    simp only [dif_neg h,dif_neg (show ¬n+i.val+1<n by omega),dif_neg (show ¬(n ≤ i.val ∧ i.val+1<2*n) by omega),
      dif_neg (show ¬(n ≤ n+i.val ∧ n+i.val+1<2*n) by omega)]
  ext i j
  have h := pair (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one,Matrix.mul_apply,dotProduct,Matrix.one_apply,Pi.single_apply,eq_comm] using h
end BBuild




namespace BBuild
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
abbrev J (n : ℕ) := ix n ⊕ ix n
def formula (t : F) (P : Matrix (J n) (J n) F) :=
  ∀ x : J n → F, (∀ i, P.mulVec x (Sum.inl i) =
    (H n t).mulVec (fun j => sg F n j * (if j∈T n t then x (Sum.inr (p n j)) else x (Sum.inl (p n j)))) i) ∧
    (∀ i, P.mulVec x (Sum.inr i) =
    (L n t).mulVec (fun j => sg F n j * (if j∈T n t then x (Sum.inl (p n j)) else x (Sum.inr (p n j)))) i)

def X (x : J n → F) (j : ℕ) := if h : 1≤j ∧ j≤2*n then x (Sum.inl ⟨j-1,by omega⟩) else 0
def Y (x : J n → F) (j : ℕ) := if h : 1≤j ∧ j≤2*n then x (Sum.inr ⟨j-1,by omega⟩) else 0

set_option maxHeartbeats 1200000 in
lemma coords (hn : 2≤n) (t : F) (P : Matrix (J n) (J n) F) (hp : formula t P) (x : J n → F) :
    let y := P.mulVec x
    let m := 2*n
    (X y n=X x 1 ∧ Y y n=Y x 1) ∧
    (X y m = (if t=0 then Y x (n+1) else X x (n+1)) ∧
     Y y m = (if t=0 then X x (n+1) else Y x (n+1))) ∧
    ∀ j : ℕ, 1≤j → j<n → let a:=(-1:F)^(n-j-1)
      X y j=(1+t)*(a*Y x (m+1-j))+t*X x (j+1) ∧
      Y y j=(1+2*t)*(a*X x (m+1-j))+(1+2*t)*Y x (j+1) ∧
      X y (n+j)= -(a*Y x (m+1-j))+X x (j+1) ∧
      Y y (n+j)=t*(a*X x (m+1-j))+(1+t)*Y x (j+1) := by
  dsimp only
  obtain ⟨l,r⟩ := hp x
  simp only [H,L,LinearMap.toMatrix'_mulVec,lin,LinearMap.coe_mk,AddHom.coe_mk] at l r
  refine ⟨?_,?_,?_⟩
  · simp only [X,Y,dif_pos (show 1≤n ∧ n≤2*n by omega),dif_pos (show 1≤1 ∧ 1≤2*n by omega),l,r,apply2]
    simp [T,sg,p,show n-1+1=n by omega,show n-(n-1)-2=0 by omega,show ¬n≤n-1 by omega,show n≠2*n by omega]
  · simp only [X,Y,dif_pos (show 1≤2*n ∧ 2*n≤2*n by omega),dif_pos (show 1≤n+1 ∧ n+1≤2*n by omega),l,r,apply2]
    simp [T,sg,p,show 2*n-1+1=2*n by omega,show n-(2*n-1)-2=0 by omega,show ¬2*n<n by omega,show 2*n-n=n by omega]
  intro j hj h
  simp only [X,Y,dif_pos (show 1≤j ∧ j≤2*n by omega),dif_pos (show 1≤j+1 ∧ j+1≤2*n by omega),
    dif_pos (show 1≤2*n+1-j ∧ 2*n+1-j≤2*n by omega),dif_pos (show 1≤n+j ∧ n+j≤2*n by omega),
    l,r,apply2,T,Finset.mem_filter,Finset.mem_univ,true_and,sg,p,Equiv.coe_fn_mk]
  simp [show j-1+1=j by omega,h,show n+j-1+1=n+j by omega,show ¬n+j<n by omega,show n≤n+j-1 by omega,
    show n+j<2*n by omega,show n+j-1-n=j-1 by omega,show n+(j-1)=n+j-1 by omega,
    show n-(j-1)-2=n-j-1 by omega,show n-(n+j-1)-2=0 by omega,show n+j≠2*n by omega,
    show 2*n-1-(j-1)=2*n+1-j-1 by omega]
end BBuild

namespace BBuild
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
def d (n i : ℕ) : ℤ := 2 * ((if i<n then (n : ℤ) else (2*n : ℕ)) - (i:ℤ))
def s (n i : ℕ) : ℤ := (2*n : ℕ)+2-2*(i:ℤ)
def sw (n : ℕ) : J n → ℤ := Sum.elim (fun i => s n (i.val+1)) (fun i => -s n (i.val+1))
def dw (n : ℕ) : J n → ℤ := Sum.elim (fun i => d n (i.val+1)) (fun i => -d n (i.val+1))

set_option maxHeartbeats 2000000 in
lemma grade (hn : 2≤n) (t : F) (P : Matrix (J n) (J n) F) (hp : formula t P)
    (i j : J n) (h : P i j ≠ 0) : dw n i = sw n j := by
  let x : J n → F := Pi.single j 1
  let y := P.mulVec x
  have eq (i : J n) : y i = P i j := by simp [y,x,Matrix.mulVec_single_one]
  have xx (a : ℕ) (ha : s n a ≠ sw n j) : X x a = 0 := by
    unfold X
    split
    · next e =>
      apply Pi.single_eq_of_ne
      intro r
      apply ha
      rw [← r]
      simp [sw,Nat.sub_add_cancel e.1]
    rfl
  have yy (a : ℕ) (ha : -s n a ≠ sw n j) : Y x a = 0 := by
    unfold Y
    split
    · next e =>
      apply Pi.single_eq_of_ne
      intro r
      apply ha
      rw [← r]
      simp [sw,Nat.sub_add_cancel e.1]
    rfl
  obtain ⟨c,b,v⟩ := coords hn t P hp x
  have all (a : ℕ) (ha : 1 ≤ a) (u : a ≤ 2*n) :
      (d n a ≠ sw n j → X y a = 0) ∧ (-d n a ≠ sw n j → Y y a = 0) := by
    by_cases m : a = n
    · subst a
      constructor
      · intro l; exact c.1.trans (xx _ (by unfold d s at *;simp at l ⊢;omega))
      intro l; exact c.2.trans (yy _ (by unfold d s at *;simp at l ⊢;omega))
    by_cases m' : a = 2*n
    · subst a
      have w : d n (2*n) = 0 := by simp [d,show ¬2*n<n by omega]
      rw [w,neg_zero]
      have z : s n (n+1) = 0 := by unfold s;omega
      constructor
      · intro l
        exact b.1.trans (by rw [xx _ (by rwa [z]),yy _ (by rwa [z,neg_zero])];simp)
      intro l
      exact b.2.trans (by rw [xx _ (by rwa [z]),yy _ (by rwa [z,neg_zero])];simp)
    have pair (q : ℕ) (hq : 1≤q) (l : q<n) :
        (d n q ≠ sw n j → X y q = 0 ∧ X y (n+q) = 0) ∧
        (-d n q ≠ sw n j → Y y q = 0 ∧ Y y (n+q) = 0) := by
      obtain ⟨e1,e2,e3,e4⟩ := v q hq l
      have e : s n (q+1) = d n q := by unfold s d;rw [if_pos l];omega
      have f : s n (2*n+1-q) = -d n q := by unfold s d;rw [if_pos l];omega
      constructor
      · intro a
        have x0 := xx (q+1) (by rwa [e])
        have y0 := yy (2*n+1-q) (by rwa [f,neg_neg])
        exact ⟨e1.trans (by rw [x0,y0];ring),e3.trans (by rw [x0,y0];ring)⟩
      intro a
      have x0 := xx (2*n+1-q) (by rwa [f])
      have y0 := yy (q+1) (by rwa [e])
      exact ⟨e2.trans (by rw [x0,y0];ring),e4.trans (by rw [x0,y0];ring)⟩
    by_cases l : a < n
    · exact ⟨fun h => ((pair a ha l).1 h).1,fun h => ((pair a ha l).2 h).1⟩
    have dl : d n a = d n (a-n) := by
      unfold d;rw [if_neg l,if_pos (show a-n<n by omega)];omega
    have z := pair (a-n) (by omega) (by omega)
    rw [show n+(a-n)=a by omega,← dl] at z
    exact ⟨fun h => (z.1 h).2,fun h => (z.2 h).2⟩
  by_contra bad
  apply h
  rw [← eq]
  rcases i with i|i
  · simpa [X] using (all (i.val+1) (by omega) (by omega)).1 bad
  simpa [Y] using (all (i.val+1) (by omega) (by omega)).2 bad
end BBuild


namespace BPack
open Matrix
lemma make {F I : Type} [Field F] [Fintype I] [DecidableEq I] (p:I≃I) (s:I→F)
    (hs:∀ i,s i*s i=1) (T:Finset I) (H L:Matrix I I F) (h:H.transpose * L=1) :
    ∃ P : (Matrix (I⊕I) (I⊕I) F)ˣ,
    (∀ x : I⊕I→F, (∑ i,P.val.mulVec x (Sum.inl i) * P.val.mulVec x (Sum.inr i))=∑ i,x (Sum.inl i)*x (Sum.inr i)) ∧
    (∀ x:I⊕I→F, (∀ i, P.val.mulVec x (Sum.inl i) = H.mulVec (fun j => s j * (if j∈T then x (Sum.inr (p j)) else x (Sum.inl (p j)))) i) ∧
      (∀ i, P.val.mulVec x (Sum.inr i) = L.mulVec (fun j => s j * (if j∈T then x (Sum.inl (p j)) else x (Sum.inr (p j)))) i)) ∧
    (Matrix.of fun i j : I => P.val (Sum.inr i) (Sum.inl j)).rank=T.card ∧ P.val.det=(-1:F)^T.card := by
  classical
  have flip : ∃ f : Equiv.Perm (I ⊕ I), (f.permMatrix F).det = (-1:F)^T.card ∧
      (∀ i, f (Sum.inl i) = if i ∈ T then Sum.inr i else Sum.inl i) ∧
      ∀ i, f (Sum.inr i) = if i ∈ T then Sum.inl i else Sum.inr i := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,by simp [det_permutation],by simp,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨f,hf,hl,hr⟩ := ih
      refine ⟨Equiv.swap (Sum.inl i) (Sum.inr i) * f,?_,?_,?_⟩
      · rw [det_permutation] at hf ⊢
        rw [map_mul,Equiv.Perm.sign_swap (by simp),Finset.card_insert_of_notMem hi,pow_succ]
        simp [hf,mul_comm]
      · intro j
        by_cases e : j = i
        · subst j; simp [hl,hi]
        · by_cases ht : j ∈ t <;> simp [ht,hl,e,Equiv.swap_apply_def,Ne.symm e]
      · intro j
        by_cases e : j = i
        · subst j; simp [hr,hi]
        · by_cases ht : j ∈ t <;> simp [ht,hr,e,Equiv.swap_apply_def,Ne.symm e]
  obtain ⟨f,hf,hl,hr⟩ := flip
  let D := diagonal s
  let R := Equiv.Perm.permMatrix F p
  let P := fromBlocks H 0 0 L * fromBlocks D 0 0 D * f.permMatrix F * fromBlocks R 0 0 R
  have hhl : H.det * L.det = 1 := by simpa using congrArg Matrix.det h
  have hd : D.det * D.det = 1 := by
    simp only [D,det_diagonal,← Finset.prod_mul_distrib,hs,Finset.prod_const_one]
  have hp : R.det * R.det = 1 := by
    simp only [R,det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with he|he <;> simp [he]
  have hdet : P.det = (-1:F)^T.card := by
    simp only [P,det_mul,det_fromBlocks_zero₂₁,hhl,hd,hp,hf,one_mul,mul_one]
  have hu : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det,hdet]
    exact isUnit_iff_ne_zero.mpr (by simp)
  let u (x : I ⊕ I → F) (j : I) := s j * (if j∈T then x (Sum.inr (p j)) else x (Sum.inl (p j)))
  let v (x : I ⊕ I → F) (j : I) := s j * (if j∈T then x (Sum.inl (p j)) else x (Sum.inr (p j)))
  have act (x : I ⊕ I → F) : P.mulVec x = Sum.elim (H.mulVec (u x)) (L.mulVec (v x)) := by
    simp only [P,← mulVec_mulVec,fromBlocks_mulVec,zero_mulVec,add_zero,zero_add,
      R,permMatrix_mulVec]
    congr 2 <;> ext i <;> by_cases hh : i ∈ T <;>
      simp [u,v,D,mulVec_diagonal,hl,hr,hh]
  refine ⟨hu.unit,?_,?_,?_,hdet⟩
  · intro x
    change (∑ i,P.mulVec x (Sum.inl i) * P.mulVec x (Sum.inr i)) = _
    rw [act]
    change H.mulVec (u x) ⬝ᵥ L.mulVec (v x) = _
    rw [dotProduct_comm,← dotProduct_transpose_mulVec, mulVec_mulVec,h,one_mulVec]
    refine Eq.trans ?_ (Equiv.sum_comp p (fun i => x (Sum.inl i) * x (Sum.inr i)))
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : i ∈ T <;> simp [u,v,e] <;>
      simp [mul_mul_mul_comm (s i) _ (s i), hs, mul_comm]
  · intro x
    change (∀ i, P.mulVec x (Sum.inl i) = _) ∧ (∀ i,P.mulVec x (Sum.inr i) = _)
    rw [act]; exact ⟨fun i => rfl,fun i => rfl⟩
  · let w := fun j => if j ∈ T then s j else (0:F)
    have eq : (Matrix.of fun i j : I => P (Sum.inr i) (Sum.inl j)) = L * diagonal w * R := by
      ext i j
      change P (Sum.inr i) (Sum.inl j) = _
      have h1 := congrFun (act (Pi.single (Sum.inl j) 1)) (Sum.inr i)
      rw [mulVec_single_one] at h1
      change P (Sum.inr i) (Sum.inl j) = L.mulVec _ i at h1
      rw [h1]
      conv_rhs => rw [← show (L * diagonal w * R).mulVec (Pi.single j 1) i = (L * diagonal w * R) i j from congrFun (mulVec_single_one _ _) i]
      rw [← mulVec_mulVec,← mulVec_mulVec]
      congr 2
      ext a
      by_cases ha : a ∈ T <;> simp [v,w,R,permMatrix_mulVec,mulVec_diagonal,ha,Pi.single_apply]
    change (Matrix.of fun i j : I => P (Sum.inr i) (Sum.inl j)).rank = _
    have hL : L.det ≠ 0 := by intro e; simp [e] at hhl
    have hR : R.det ≠ 0 := by intro e; simp [e] at hp
    have nz (i : I) : s i ≠ 0 := by intro e; simpa [e] using hs i
    rw [eq, rank_mul_eq_left_of_det_ne_zero R _ hR,rank_mul_eq_right_of_det_ne_zero L _ hL, rank_diagonal]
    simp [w,nz]
end BPack

namespace BSlot
open Matrix Finset
set_option maxHeartbeats 800000 in
theorem act : (by
  classical
  exact
    ∀ (F : Type) [Field F] (n : ℕ) (hn : 2 ≤ n),
    let m := 2 * n
    let r := n - 1
    let I := Fin m
    let J := I ⊕ I
    let E := fun a b : ℕ => Matrix.of fun i j : I =>
      if i.val + 1 = a ∧ j.val + 1 = b then (1 : F) else 0
    let A := fun a b : ℕ => Matrix.fromBlocks (E a b) 0 0 (-(E b a))
    let B : ℕ → ℕ → Matrix J J F := fun a b => Matrix.fromBlocks (0 : Matrix I I F) 0 (E b a - E a b) 0
    let chain := fun a b : ℕ => ∑ i ∈ Finset.Ico a b, A (i+1) i
    let sw := chain 1 m
    let f := fun t : F => chain 1 r - A m r + B r m + chain n (m-1) +
      B (m-1) m + t • A 1 n
    ∀ (t : F) (x : J → F) (i : I),
      let a := i.val+1
      let X := fun j : ℕ => if h : 1 ≤ j ∧ j ≤ m then x (Sum.inl ⟨j-1,by omega⟩) else 0
      let Y := fun j : ℕ => if h : 1 ≤ j ∧ j ≤ m then x (Sum.inr ⟨j-1,by omega⟩) else 0
      (f t).mulVec x (Sum.inl i) =
        (if a=1 then t*X n else if a=n then 0 else if a=m then -X r else X (a-1)) ∧
      (f t).mulVec x (Sum.inr i) =
        (if a=r then Y m - X m else if a=m then X r + X (m-1)
         else if a=m-1 then -X m else -Y (a+1)) - (if a=n then t*Y 1 else 0) ∧
      sw.mulVec x (Sum.inl i) = X (a-1) ∧ sw.mulVec x (Sum.inr i) = -Y (a+1)) := by
  classical
  intro F _ n hn m r I J E A B chain sw f t x i a X Y
  have hE (j k : ℕ) (v : I → F) : (E j k).mulVec v i =
      if a=j then (if h : 1 ≤ k ∧ k ≤ m then v ⟨k-1,by omega⟩ else 0) else 0 := by
    rw [mulVec,dotProduct]
    by_cases he : a=j
    · rw [if_pos he]
      split
      · rename_i h
        rw [Finset.sum_eq_single (⟨k-1,by omega⟩ : I)]
        · simp [E,show i.val+1=j from he, Nat.sub_add_cancel h.1]
        · intro y _ hy
          have hne : y.val + 1 ≠ k := by
            intro e
            exact hy (Fin.ext (by simp;omega))
          simp [E,hne]
        · simp
      · rename_i h
        apply Finset.sum_eq_zero
        intro y _
        have : y.val +1 ≠ k := by omega
        simp [E,this]
    · simp [he,E,show i.val+1 ≠ j from he]
  have al (j k : ℕ) : (A j k).mulVec x (Sum.inl i) = if a=j then X k else 0 := by
    simp only [A,fromBlocks_mulVec, Sum.elim_inl,zero_mulVec,add_zero,hE]; rfl
  have ar (j k : ℕ) : (A j k).mulVec x (Sum.inr i) = if a=k then -Y j else 0 := by
    simp only [A,fromBlocks_mulVec, Sum.elim_inr,zero_mulVec,zero_add,neg_mulVec,Pi.neg_apply,hE]
    split <;> simp [Y]
  have bl (j k : ℕ) : (B j k).mulVec x (Sum.inl i) = 0 := by
    unfold B; rw [fromBlocks_mulVec]; simp
  have br (j k : ℕ) : (B j k).mulVec x (Sum.inr i) = (if a=k then X j else 0) - (if a=j then X k else 0) := by
    unfold B; rw [fromBlocks_mulVec]; simp only [Sum.elim_inr,zero_mulVec,add_zero,sub_mulVec,Pi.sub_apply,hE]; rfl
  have cl (j k : ℕ) : (chain j k).mulVec x (Sum.inl i) =
      if j ≤ a-1 ∧ a-1 < k then X (a-1) else 0 := by
    simp only [chain, sum_mulVec, Finset.sum_apply, al,show ∀ b, a=b+1 ↔ a-1=b from by intro b; omega,
      Finset.sum_ite_eq,Finset.mem_Ico]
  have cr (j k : ℕ) : (chain j k).mulVec x (Sum.inr i) =
      if j ≤ a ∧ a < k then -Y (a+1) else 0 := by
    simp only [chain, sum_mulVec, Finset.sum_apply, ar,Finset.sum_ite_eq,Finset.mem_Ico]
  have ha : 1 ≤ a ∧ a ≤ m := by omega
  have X0 : X 0 = 0 := by simp [X]
  have Ym : Y (m+1) = 0 := by simp [Y]
  simp only [f,sw,add_mulVec,sub_mulVec,smul_mulVec,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,al,ar,bl,br,cl,cr]
  refine ⟨?_,?_,?_,?_⟩
  · split_ifs <;> first | omega | ring
  · split_ifs <;> first | omega | ring
  · split
    · rfl
    · rw [show a=1 by omega]; exact X0.symm
  · split
    · rfl
    · rw [show a=m by omega,Ym,neg_zero]
end BSlot

namespace BSlot
open Matrix
open scoped Classical
set_option maxHeartbeats 1200000 in
lemma go {F : Type} [Field F] (n : ℕ) (hn : 2 ≤ n) (t : F) (ht : t = 0 ∨ t = -1)
    (X Y U V W Z C D : ℕ → F)
    (w : ∀ j, 1 ≤ j → j ≤ 2*n → W j = X (j-1) ∧ Z j = -Y (j+1))
    (x0 : X 0 = 0) (ym : Y (2*n+1) = 0) :
    let m := 2*n
    let r := n-1
    let pat := fun (L R S T : ℕ → F) =>
      (S n = L 1 ∧ T n = R 1) ∧
      (S m = (if t=0 then R (n+1) else L (n+1)) ∧ T m = (if t=0 then L (n+1) else R (n+1))) ∧
      ∀ j : ℕ, 1 ≤ j → j < n →
        let a := (-1:F)^(n-j-1)
        S j=(1+t)*(a*R (m+1-j))+t*L (j+1) ∧
        T j=(1+2*t)*(a*L (m+1-j))+(1+2*t)*R (j+1) ∧
        S (n+j)= - (a*R (m+1-j))+L (j+1) ∧
        T (n+j)=t*(a*L (m+1-j))+(1+t)*R (j+1)
    pat X Y U V → pat W Z C D → ∀ i, 1 ≤ i → i ≤ m →
      (if i=1 then t*U n else if i=n then 0 else if i=m then -U r else U (i-1)) = C i ∧
      (if i=r then V m - U m else if i=m then U r + U (m-1)
         else if i=m-1 then -U m else -V (i+1)) - (if i=n then t*V 1 else 0) = D i := by
  intro m r pat p q i hi hi'
  have wr := w (n+1) (by omega) (by omega)
  have p1 := p.2.2 1 (by omega) (by omega)
  have pr := p.2.2 r (by omega) (by omega)
  have eqr : n+r=m-1 := by omega
  simp only [show n-r-1=0 by omega, pow_zero,show m+1-r=n+2 by omega,
    show r+1=n by omega,eqr] at pr
  by_cases e : i=n
  · subst i
    rw [if_neg (by omega), if_pos rfl, if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos rfl,q.1.1,q.1.2,(w 1 (by omega) (by omega)).1,
      (w 1 (by omega) (by omega)).2,x0,p1.2.2.2,p1.2.1]
    rcases ht with h|h <;> subst t <;> constructor <;> ring
  by_cases e' : i=m
  · subst i
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl,
      if_neg (by omega),q.2.1.1,q.2.1.2,wr.1,wr.2,pr.1,pr.2.2.1]
    rcases ht with h|h <;> subst t <;> simp <;> ring
  obtain ⟨j,hj,hjn,ij⟩ : ∃ j, 1 ≤ j ∧ j < n ∧ (i=j ∨ i=n+j) := by
    by_cases h : i<n
    · exact ⟨i,hi,h,Or.inl rfl⟩
    · exact ⟨i-n,by omega,by omega,Or.inr (by omega)⟩
  have qj := q.2.2 j hj hjn
  have wj := w (j+1) (by omega) (by omega)
  have wk := w (m+1-j) (by omega) (by omega)
  simp only [wj.1,wj.2,wk.1,wk.2,Nat.add_sub_cancel] at qj
  have l : (if j=1 then t*U n else U (j-1)) = C j ∧ U (n+j-1)=C (n+j) := by
    rw [qj.1,qj.2.2.1]
    by_cases h : j=1
    · subst j
      rw [if_pos rfl,show n+1-1=n by omega,p.1.1,show m+1-1+1=2*n+1 by omega,ym]
      constructor <;> ring
    · have pj := p.2.2 (j-1) (by omega) (by omega)
      rw [if_neg h,show n+j-1=n+(j-1) by omega,pj.1,pj.2.2.1,
        show n-(j-1)-1=n-j-1+1 by omega,pow_succ,show m+1-(j-1)=m+1-j+1 by omega,
        show j-1+1=j by omega]
      constructor <;> ring
  have b : (if j=r then V m-U m else -V (j+1)) = D j ∧
      (if n+j=m-1 then -U m else -V (n+j+1)) = D (n+j) := by
    rw [qj.2.1,qj.2.2.2]
    by_cases h : j=r
    · subst j
      rw [if_pos rfl,if_pos eqr,p.2.1.1,p.2.1.2,show n-r-1=0 by omega,pow_zero,
         show m+1-r-1=n+1 by omega,show r+1=n by omega]
      rcases ht with h|h <;> subst t <;> simp <;> ring
    · have pj := p.2.2 (j+1) (by omega) (by omega)
      rw [if_neg h,if_neg (by omega),show n+j+1=n+(j+1) by omega,pj.2.1,pj.2.2.2,
        show n-j-1=n-(j+1)-1+1 by omega,pow_succ,show m+1-j-1=m+1-(j+1) by omega]
      constructor <;> ring
  rcases ij with h|h <;> subst i
  · simpa only [if_neg (show j≠n by omega),if_neg (show j≠m by omega),
      if_neg (show j≠m-1 by omega),sub_zero] using And.intro l.1 b.1
  · simpa only [if_neg (show n+j≠1 by omega),if_neg (show n+j≠n by omega),
      if_neg (show n+j≠m by omega), if_neg (show n+j≠r by omega),sub_zero] using And.intro l.2 b.2
end BSlot

namespace BSlot
open Matrix Finset
set_option maxHeartbeats 800000 in
theorem inter : (by
  classical
  exact
    ∀ (F : Type) [Field F] (n : ℕ) (hn : 2 ≤ n),
    let m := 2 * n
    let r := n - 1
    let I := Fin m
    let J := I ⊕ I
    let E := fun a b : ℕ => Matrix.of fun i j : I =>
      if i.val + 1 = a ∧ j.val + 1 = b then (1 : F) else 0
    let A := fun a b : ℕ => Matrix.fromBlocks (E a b) 0 0 (-(E b a))
    let B : ℕ → ℕ → Matrix J J F := fun a b => Matrix.fromBlocks (0 : Matrix I I F) 0 (E b a - E a b) 0
    let chain := fun a b : ℕ => ∑ i ∈ Finset.Ico a b, A (i+1) i
    let sw := chain 1 m
    let f := fun t : F => chain 1 r - A m r + B r m + chain n (m-1) +
      B (m-1) m + t • A 1 n
    ∀ (t : F), (t=0 ∨ t= -1) → ∀ P : Matrix J J F,
    (∀ x : J → F,
      let X := fun j : ℕ => if h : 1 ≤ j ∧ j ≤ m then x (Sum.inl ⟨j-1,by omega⟩) else 0
      let Y := fun j : ℕ => if h : 1 ≤ j ∧ j ≤ m then x (Sum.inr ⟨j-1,by omega⟩) else 0
      let U := fun j : ℕ => if h : 1 ≤ j ∧ j ≤ m then P.mulVec x (Sum.inl ⟨j-1,by omega⟩) else 0
      let V := fun j : ℕ => if h : 1 ≤ j ∧ j ≤ m then P.mulVec x (Sum.inr ⟨j-1,by omega⟩) else 0
      (U n = X 1 ∧ V n = Y 1) ∧
      (U m = (if t=0 then Y (n+1) else X (n+1)) ∧ V m = (if t=0 then X (n+1) else Y (n+1))) ∧
      ∀ j : ℕ, 1 ≤ j → j < n →
        let a := (-1:F)^(n-j-1)
        U j=(1+t)*(a*Y (m+1-j))+t*X (j+1) ∧
        V j=(1+2*t)*(a*X (m+1-j))+(1+2*t)*Y (j+1) ∧
        U (n+j)= - (a*Y (m+1-j))+X (j+1) ∧
        V (n+j)=t*(a*X (m+1-j))+(1+t)*Y (j+1)) →
      f t * P = P * sw) := by
  classical
  intro F _ n hn m r I J E A B chain sw f t ht P hP
  let L := fun (x : J → F) (j : ℕ) => if h : 1 ≤ j ∧ j ≤ m then x (Sum.inl ⟨j-1,by omega⟩) else 0
  let R := fun (x : J → F) (j : ℕ) => if h : 1 ≤ j ∧ j ≤ m then x (Sum.inr ⟨j-1,by omega⟩) else 0
  have vec (x : J → F) : (f t * P).mulVec x = (P * sw).mulVec x := by
    rw [← mulVec_mulVec,← mulVec_mulVec]
    have w (j : ℕ) (h : 1 ≤ j) (h' : j ≤ m) :
        L (sw.mulVec x) j = L x (j-1) ∧ R (sw.mulVec x) j = -R x (j+1) := by
      have s := (act F n hn t x ⟨j-1,by omega⟩).2.2
      change sw.mulVec x (Sum.inl ⟨j-1,by omega⟩) = L x (j-1+1-1) ∧
        sw.mulVec x (Sum.inr ⟨j-1,by omega⟩) = -R x (j-1+1+1) at s
      rw [Nat.sub_add_cancel h] at s
      unfold L R at *
      simp only [dif_pos (show 1 ≤ j ∧ j ≤ m from ⟨h,h'⟩)]
      exact s
    have hh (i : I) := go n hn t ht (L x) (R x) (L (P.mulVec x)) (R (P.mulVec x))
      (L (sw.mulVec x)) (R (sw.mulVec x)) (L (P.mulVec (sw.mulVec x))) (R (P.mulVec (sw.mulVec x)))
      w (by simp [L]) (by simp [R,m]) (hP x) (hP (sw.mulVec x)) (i.val+1) (by omega) (by omega)
    funext y
    rcases y with i|i
    · refine (act F n hn t (P.mulVec x) i).1.trans ((hh i).1.trans ?_)
      simp [L,show i.val+1 ≤ m by omega]
    · refine (act F n hn t (P.mulVec x) i).2.1.trans ((hh i).2.trans ?_)
      simp [R,show i.val+1 ≤ m by omega]
  ext i j
  simpa using congrFun (vec (Pi.single j 1)) i
end BSlot

theorem Conjectures.LanglandsBridges.V4BGradedSiegelNilpotentConjugation : (by
  classical
  exact
    ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n →
    let m := 2 * n
    let r := n - 1
    let I := Fin m
    let J := I ⊕ I
    let E := fun a b : ℕ => Matrix.of fun i j : I =>
      if i.val + 1 = a ∧ j.val + 1 = b then (1 : F) else 0
    let A := fun a b : ℕ => Matrix.fromBlocks (E a b) 0 0 (-(E b a))
    let B : ℕ → ℕ → Matrix J J F := fun a b => Matrix.fromBlocks (0 : Matrix I I F) 0 (E b a - E a b) 0
    let chain := fun a b : ℕ => ∑ i ∈ Finset.Ico a b, A (i+1) i
    let sw := chain 1 m
    let f := fun t : F => chain 1 r - A m r + B r m + chain n (m-1) +
      B (m-1) m + t • A 1 n
    let Q := fun x : J → F => ∑ i : I, x (Sum.inl i) * x (Sum.inr i)
    let liftWt := fun d : I → ℤ => Sum.elim d (fun i => -d i)
    let D := liftWt fun i => 2 * ((if i.val + 1 < n then (n : ℤ) else (m : ℤ)) -
      ((i.val : ℤ) + 1))
    let S := liftWt fun i => (m : ℤ) + 2 - 2 * ((i.val : ℤ) + 1)
    ∀ t : F, t = 0 ∨ t = -1 →
      let c := if t = 0 then n else n - 1
      ∃ P : (Matrix J J F)ˣ,
        (∀ x : J → F, Q (P.val.mulVec x) = Q x) ∧
        (∀ i j : J, P.val i j ≠ 0 → D i = S j) ∧
        f t * P.val = P.val * sw ∧
        (Matrix.of fun i j : I => P.val (Sum.inr i) (Sum.inl j)).rank = c ∧
        P.val.det = (-1 : F) ^ c) := by
  classical
  intro F _ n hn m r I J E A B chain sw f Q liftWt D S t ht c
  obtain ⟨P,hq,hp,hr,hd⟩ := BPack.make (BBuild.p n) (BBuild.sg F n)
    (BBuild.sg2 F n) (BBuild.T n t) _ _ (BBuild.dual t ht n)
  have cc : (BBuild.T n t).card = c := BBuild.card hn t
  refine ⟨P,hq,?_,?_,hr.trans cc,hd.trans (congrArg (fun j => (-1:F)^j) cc)⟩
  · intro i j h
    have w := BBuild.grade hn t P.val hp i j h
    simpa only [D,S,liftWt,BBuild.dw,BBuild.sw,BBuild.d,BBuild.s,m,Nat.cast_add,Nat.cast_one] using w
  exact BSlot.inter F n hn t ht P.val (BBuild.coords hn t P.val hp)
