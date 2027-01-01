import Conjectures.Langlands.FeiginFrenkelCriticalCenterAndOperIsomorphism.Symbols
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/- Infinitesimal conjugation leaves characteristic coefficients fixed. -/

noncomputable section
namespace ArcSeq
open TrivSqZeroExt
variable {B : Type} [CommRing B] {n : ℕ}

abbrev Dual (B : Type) := TrivSqZeroExt B B
def eps (B : Type) [CommRing B] : Dual B := inr 1

theorem eps_mul (b : B) : eps B * (inlHom B B b) = inr b := by
  rw [mul_comm,inlHom_apply,eps,inl_mul_inr,smul_eq_mul,mul_one]

def firstOrder (D : B →+ B) (d1 : D 1 = 0)
    (dm : ∀ x y, D (x*y) = x * D y + y * D x) : B →+* Dual B where
  toFun x := inl x + inr (D x)
  map_zero' := by simp
  map_one' := by simp [d1]
  map_add' := by intro x y; simp only [map_add,inl_add,inr_add]; abel
  map_mul' := by
    intro x y
    rw [dm,inr_add,add_mul,mul_add,mul_add,inr_mul_inr,add_zero,
      mul_comm (inr (D x) : Dual B) _,inl_mul_inr,inl_mul_inr,smul_eq_mul,smul_eq_mul,
      inl_mul,add_assoc]

def minSum (M : Matrix (Fin n) (Fin n) B) (d : ℕ) :=
  ∑ s ∈ Finset.univ.powersetCard d, (M.submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det

theorem minSum_map {C : Type} [CommRing C] (f : B →+* C) (M : Matrix (Fin n) (Fin n) B) (d : ℕ) :
    f (minSum M d) = minSum (f.mapMatrix M) d := by
  simp only [minSum,map_sum,RingHom.map_det_submatrix,RingHom.mapMatrix_apply]

theorem minSum_eq {d : ℕ} (hd : d ≤ n) (M N : Matrix (Fin n) (Fin n) B)
    (e : M.charpoly = N.charpoly) : minSum M d = minSum N d := by
  have h := congrArg (fun p : Polynomial B => p.coeff (Fintype.card (Fin n) - d)) e
  have t : d ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  rw [Matrix.charpoly_coeff_eq_sum_minors M d t,Matrix.charpoly_coeff_eq_sum_minors N d t] at h
  exact ((isUnit_one.neg.pow d).mul_left_cancel h)

theorem conj_cancel (e : B) (he : e * e = 0) (X H : Matrix (Fin n) (Fin n) B) :
    (1 + e • H) * (X * (1 - e • H)) =
      X + e • (H * X - X * H) ∧
    X * (1 - e • H) * (1 + e • H) = X := by
  have h (A C : Matrix (Fin n) (Fin n) B) : e • A * (e • C) = 0 := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,he,zero_smul]
  constructor
  · rw [mul_sub,mul_one,add_mul,one_mul,mul_sub,mul_smul_comm e,
      h,sub_zero,smul_mul_assoc,smul_sub]
    abel
  rw [mul_assoc,sub_mul,one_mul,mul_add,mul_one,h,add_zero,add_sub_cancel_right,mul_one]

theorem fixed_minSum (D : B →+ B) (d1 : D 1 = 0)
    (dm : ∀ x y, D (x*y) = x * D y + y * D x)
    (M H : Matrix (Fin n) (Fin n) B)
    (he : ∀ a b, D (M a b) = (H*M-M*H) a b) {d : ℕ} (hd : d ≤ n) :
    D (minSum M d) = 0 := by
  let f := firstOrder D d1 dm
  let g := inlHom B B
  let X := g.mapMatrix M
  let K := g.mapMatrix H
  have eq : f.mapMatrix M = X + eps B • (K*X-X*K) := by
    change f.mapMatrix M = g.mapMatrix M + eps B •
      (g.mapMatrix H * g.mapMatrix M - g.mapMatrix M * g.mapMatrix H)
    rw [← map_mul,← map_mul,← map_sub]
    apply Matrix.ext
    intro a b
    simp only [Matrix.add_apply,Matrix.smul_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    change inl (M a b) + inr (D (M a b)) = inl (M a b) + eps B * (inlHom B B ((H*M-M*H) a b))
    rw [eps_mul,he]
  have h : f (minSum M d) = g (minSum M d) := by
    rw [minSum_map,minSum_map,eq]
    apply minSum_eq hd
    rw [← (conj_cancel (eps B) (by rw [eps,inr_mul_inr]) X K).1,Matrix.charpoly_mul_comm,(conj_cancel (eps B) (by rw [eps,inr_mul_inr]) X K).2]
  change (inl (minSum M d) + inr (D (minSum M d)) : Dual B) = inl (minSum M d) at h
  simpa using congrArg TrivSqZeroExt.snd h

variable [Algebra ℂ B] (δ : Derivation ℂ B B)

def diff : PowerSeries B →+ PowerSeries B where
  toFun p := PowerSeries.mk fun k => δ (PowerSeries.coeff k p)
  map_zero' := by apply PowerSeries.ext; intro k; simp
  map_add' p q := by apply PowerSeries.ext; intro k; simp

theorem diff_coeff (k : ℕ) (p : PowerSeries B) :
    PowerSeries.coeff k (diff δ p) = δ (PowerSeries.coeff k p) := PowerSeries.coeff_mk k (fun j => δ (PowerSeries.coeff j p))

theorem diff_one : diff δ 1 = 0 := by
  apply PowerSeries.ext
  intro k
  rw [diff_coeff,PowerSeries.coeff_one,map_zero]
  split
  · exact δ.map_one_eq_zero
  exact map_zero _

theorem diff_mul (p q : PowerSeries B) : diff δ (p*q) = p*diff δ q + q*diff δ p := by
  apply PowerSeries.ext
  intro k
  rw [mul_comm q,map_add,diff_coeff,PowerSeries.coeff_mul,map_sum,PowerSeries.coeff_mul,
    PowerSeries.coeff_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,diff_coeff,diff_coeff,mul_comm (δ _)]

end ArcSeq
end

/- Strict maximality of the antidiagonal for a concave weight. -/

namespace ArcSeq
open Finset
variable {n d : ℕ}

def rankWeight (n i : ℕ) := (2*n)^2 - i^2

theorem rank_eq (i : ℕ) (h : i ≤ 2*n) :
    rankWeight n i + i^2 = (2*n)^2 := Nat.sub_add_cancel (Nat.pow_le_pow_left h _)

theorem small_sum (s : Finset (Fin n)) (hs : s.card = d) :
    d*(d-1) ≤ (∑ i : s, i.val.val) * 2 := by
  let e := s.orderIsoOfFin hs
  have h (i : Fin d) : i.val ≤ (e i).val.val := by
    induction i using WellFounded.induction (measure (fun i : Fin d => i.val)).wf with
    | h i ih =>
      by_cases u : i.val = 0
      · omega
      let j : Fin d := ⟨i.val-1,by omega⟩
      have he : j.val+1 = i.val := by dsimp [j]; omega
      have hp := ih j (show j.val < i.val by omega)
      have ht : (e j).val.val < (e i).val.val := e.strictMono (show j.val < i.val by omega)
      omega
  rw [← Equiv.sum_comp e.toEquiv (fun i : s => i.val.val),← Finset.sum_range_id_mul_two,
    ← Fin.sum_univ_eq_sum_range]
  exact Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun i _ => h i))

theorem anti_strict (s : Finset (Fin n)) (hs : s.card = d) (π : Equiv.Perm s)
    (ne : ¬∀ i : s, (π i).val.val + i.val.val = d-1) :
    (∑ i : s, rankWeight n ((π i).val.val+i.val.val)) < d * rankWeight n (d-1) := by
  let x : s → ℕ := fun i => (π i).val.val+i.val.val
  have hd : d ≤ n := by simpa [hs] using card_le_univ s
  have hm : d * (d-1) ≤ ∑ i, x i := by
    unfold x
    rw [Finset.sum_add_distrib,Equiv.sum_comp π (fun i => i.val.val),← Nat.mul_two]
    exact small_sum s hs
  have hquad (i : s) : rankWeight n (x i) + 2*(d-1)*x i ≤ rankWeight n (d-1) + 2*(d-1)*(d-1) := by
    have a := rank_eq (n := n) (x i) (by dsimp [x]; omega)
    have b := rank_eq (n := n) (d-1) (by omega)
    rcases le_total (x i) (d-1) with h|h
    · have e : d-1-x i + x i = d-1 := by omega
      nlinarith only [a,b,Nat.zero_le ((d-1-x i)^2),congrArg (fun t : ℕ => t^2) e,congrArg (fun t => t*x i) e]
    have e : x i-(d-1) + (d-1) = x i := by omega
    nlinarith only [a,b,Nat.zero_le ((x i-(d-1))^2),congrArg (fun t : ℕ => t^2) e,congrArg (fun t => t*(d-1)) e]
  obtain ⟨i,hi⟩ := not_forall.mp ne
  have hne : x i ≠ d-1 := hi
  have strict : rankWeight n (x i) + 2*(d-1)*x i < rankWeight n (d-1) + 2*(d-1)*(d-1) := by
    have a := rank_eq (n := n) (x i) (by dsimp [x]; omega)
    have b := rank_eq (n := n) (d-1) (by omega)
    rcases lt_or_gt_of_ne hne with h|h
    · have z : 0 < (d-1-x i)^2 := Nat.pow_pos (by omega)
      have e : d-1-x i + x i = d-1 := by omega
      nlinarith only [a,b,z,congrArg (fun t : ℕ => t^2) e,congrArg (fun t => t*x i) e]
    have z : 0 < (x i-(d-1))^2 := Nat.pow_pos (by omega)
    have e : x i-(d-1) + (d-1) = x i := by omega
    nlinarith only [a,b,z,congrArg (fun t : ℕ => t^2) e,congrArg (fun t => t*(d-1)) e]
  have ht := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hquad j)
    ⟨i,Finset.mem_univ _,strict⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    hs,smul_eq_mul,mul_add] at ht
  have le : d*(2*(d-1)*(d-1)) ≤ 2*(d-1)*∑ j, x j :=
    calc
      _ = 2*(d-1)*(d*(d-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  change ∑ i, rankWeight n (x i) < _
  omega

def first (n d : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < d

theorem first_card (h : d ≤ n) : (first n d).card = d := by
  have e : first n d = Finset.univ.map (Fin.castLEEmb h) := by
    ext a
    simp only [first,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro ha; exact ⟨⟨_,ha⟩,rfl⟩
    rintro ⟨b,rfl⟩
    exact b.isLt
  rw [e,card_map,card_univ,Fintype.card_fin]

theorem first_unique (h : d ≤ n) (s : Finset (Fin n)) (hs : s.card = d)
    (π : Equiv.Perm s) (hd : 0 < d)
    (eq : ∀ i : s, (π i).val.val + i.val.val = d-1) : s = first n d := by
  apply Finset.eq_of_subset_of_card_le _ ((first_card h).trans hs.symm).le
  intro a ha
  have e := eq ⟨a,ha⟩
  exact mem_filter.mpr ⟨mem_univ _,by dsimp at e; omega⟩

def flip (h : d ≤ n) (i : first n d) : first n d :=
  have a : i.val.val < d := (mem_filter.mp i.property).2
  ⟨⟨d-1-i.val.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩⟩

theorem flip_eq (h : d ≤ n) (i : first n d) :
    (flip h i).val.val + i.val.val = d-1 := by
  have a : i.val.val < d := (mem_filter.mp i.property).2
  dsimp [flip]
  omega

def opposite (h : d ≤ n) : Equiv.Perm (first n d) :=
  Function.Involutive.toPerm (flip h) (fun i => by
    have a := flip_eq h i
    have b := flip_eq h (flip h i)
    exact Subtype.ext (Fin.ext (by omega)))

theorem opposite_eq (h : d ≤ n) (i : first n d) :
    (opposite h i).val.val + i.val.val = d-1 := flip_eq h i

end ArcSeq

/- Regularity of the jet coefficients of products in disjoint variables. -/

noncomputable section
namespace ArcSeq
variable {B : Type} [CommRing B]
def push (I : Ideal B) (x : B) := I ⊔ Ideal.span {x}
def regular (I : Ideal B) (x : B) : Prop := ∀ z, x*z ∈ I → z ∈ I

def sequence (I : Ideal B) : List B → Prop
  | [] => True
  | x::l => regular I x ∧ sequence (push I x) l

variable {I : Ideal B} {x y a b : B}

theorem mem : y ∈ push I x ↔ ∃ z, y - x*z ∈ I := by
  rw [push,Submodule.mem_sup]
  constructor
  · rintro ⟨p,hp,q,hq,rfl⟩
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hq
    exact ⟨z,by rw [add_sub_cancel_right]; exact hp⟩
  rintro ⟨z,hz⟩
  exact ⟨_,hz,_,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,sub_add_cancel _ _⟩

theorem self (I : Ideal B) (x : B) : x ∈ push I x :=
  mem.mpr ⟨1,by rw [mul_one,sub_self]; exact I.zero_mem⟩

theorem le_push (I : Ideal B) (x : B) : I ≤ push I x := le_sup_left

theorem swap (I : Ideal B) (x y : B) : push (push I x) y = push (push I y) x := by
  unfold push
  rw [sup_right_comm]

theorem regular.swap (ha : regular I a) (hx : regular (push I a) x) : regular (push I x) a := by
  intro y hy
  obtain ⟨z,hz⟩ := mem.mp hy
  have h : x*z ∈ push I a := mem.mpr ⟨y,by rw [← neg_sub]; exact I.neg_mem hz⟩
  obtain ⟨t,ht⟩ := mem.mp (hx z h)
  exact mem.mpr ⟨t,ha _ (by
    rw [show a*(y-x*t) = a*y-x*z+x*(z-a*t) by ring]
    exact I.add_mem hz (I.mul_mem_left _ ht))⟩

theorem regular.mul (ha : regular I a) (hb : regular I b) : regular I (a*b) := by
  intro y h
  rw [mul_assoc] at h
  exact hb _ (ha _ h)

theorem sequence.mul (ha : regular I a) {l : List B}
    (sa : sequence (push I a) l) (sb : sequence (push I b) l) : sequence (push I (a*b)) l := by
  induction l generalizing I with
  | nil => exact trivial
  | cons x l ih =>
    rw [sequence] at sa sb ⊢
    constructor
    · intro t ht
      obtain ⟨z,hz⟩ := mem.mp ht
      have h : x*t ∈ push I a := mem.mpr ⟨b*z,by rwa [← mul_assoc]⟩
      obtain ⟨q,hq⟩ := mem.mp (sa.1 _ h)
      have he : x*q ∈ push I b := mem.mpr ⟨z,ha _ (by
        rw [show a*(x*q-b*z) = x*t-(a*b)*z-x*(t-a*q) by ring]
        exact I.sub_mem hz (I.mul_mem_left _ hq))⟩
      obtain ⟨r,hr⟩ := mem.mp (sb.1 _ he)
      exact mem.mpr ⟨r,by
        rw [show t-a*b*r = t-a*q+a*(q-b*r) by ring]
        exact I.add_mem hq (I.mul_mem_left _ hr)⟩
    rw [swap]
    apply ih (ha.swap sa.1)
    · rw [swap]; exact sa.2
    rw [swap]; exact sb.2

theorem sequence.prod {α : Type} (s : Finset α) (f : α → B) {l : List B}
    (h : ∀ i ∈ s, sequence I (f i :: l)) : sequence I (s.prod f :: l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,sequence]
    refine ⟨fun z hz => by rwa [one_mul] at hz,?_⟩
    have hall (J : Ideal B) (hJ : ∀ a, a ∈ J) (t : List B) : sequence J t := by
      induction t generalizing J with
      | nil => trivial
      | cons x t ih => exact ⟨fun z _ => hJ z,ih _ (fun a => le_push _ x (hJ a))⟩
    exact hall _ (fun a => mem.mpr ⟨a,by rw [one_mul,sub_self]; exact I.zero_mem⟩) l
  | insert i s hi ih =>
    have a := h i (Finset.mem_insert_self _ _)
    have b := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,sequence]
    rw [sequence] at a b
    exact ⟨a.1.mul b.1,sequence.mul a.1 a.2 b.2⟩

theorem sequence.congr {l : List B} (h : x - y ∈ I) (hy : sequence I (y::l)) :
    sequence I (x::l) := by
  have e : push I x = push I y := by
    apply le_antisymm
    · apply sup_le (le_push _ _)
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem.mpr ⟨1,by rw [mul_one]; exact h⟩))
    apply sup_le (le_push _ _)
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem.mpr ⟨1,by rw [mul_one,← neg_sub]; exact I.neg_mem h⟩))
  rw [sequence,e]
  rw [sequence] at hy
  refine ⟨?_,hy.2⟩
  intro t ht
  apply hy.1
  rw [show y*t = x*t-t*(x-y) by ring]
  exact I.sub_mem ht (I.mul_mem_left _ h)

end ArcSeq
end

noncomputable section
namespace ArcSeq
open MvPolynomial
variable {α β : Type}
abbrev Jets (α : Type) := MvPolynomial (ℕ × α) ℂ
def kill (s : α → ℕ) : Jets α →ₐ[ℂ] Jets α :=
  aeval fun z => if z.1 < s z.2 then 0 else X z

def zeros (s : α → ℕ) : Ideal (Jets α) := RingHom.ker (kill s).toRingHom

theorem kill_X (s : α → ℕ) (i : ℕ) (a : α) :
    kill s (X (i,a)) = if i < s a then 0 else X (i,a) := by rw [kill,aeval_X]

theorem zero_mem (s : α → ℕ) (p : Jets α) : p ∈ zeros s ↔ kill s p = 0 := Iff.rfl

theorem zeros_nil : zeros (0 : α → ℕ) = ⊥ := by
  have e : kill (0 : α → ℕ) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,a⟩
    rw [kill_X,Pi.zero_apply,ite_eq_right (Nat.not_lt_zero _)]
    rfl
  ext p
  rw [zero_mem,e]
  simp

theorem kill_idem (s : α → ℕ) (p : Jets α) : kill s (kill s p) = kill s p := by
  have h : (kill s).comp (kill s) = kill s := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,a⟩
    rw [AlgHom.comp_apply,kill_X]
    split
    · rw [map_zero]
    rw [kill_X,ite_eq_right (by assumption)]
  exact DFunLike.congr_fun h p

theorem variable_regular (s : α → ℕ) (a : α) : regular (zeros s) (X (s a,a)) := by
  intro p h
  rw [zero_mem,map_mul,kill_X,ite_eq_right (by omega)] at h
  exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)

variable [DecidableEq α]

def bump (s : α → ℕ) (a : α) (b : α) := s b + if b = a then 1 else 0

theorem zeros_push (s : α → ℕ) (a : α) :
    push (zeros s) (X (s a,a)) = zeros (bump s a) := by
  let t := bump s a
  have e : (kill t).comp (kill s) = kill t := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,b⟩
    rw [AlgHom.comp_apply,kill_X]
    split
    · rw [map_zero,kill_X,ite_eq_left (by dsimp [t,bump]; omega)]
    rfl
  apply le_antisymm
  · apply sup_le
    · intro p hp
      rw [zero_mem] at hp
      have h := DFunLike.congr_fun e p
      rw [AlgHom.comp_apply,hp,map_zero] at h
      exact h.symm
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change kill (bump s a) (X (s a,a)) = 0
    rw [kill_X,ite_eq_left (by simp [bump])]
  let I := push (zeros s) (X (s a,a))
  have step (p : Jets α) : kill s p - kill t p ∈ I := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [kill,kill,aeval_C,aeval_C,sub_self]; exact I.zero_mem
    | add p q hp hq =>
      rw [map_add,map_add,add_sub_add_comm]
      exact I.add_mem hp hq
    | mul_X p z hp =>
      have hz : kill s (X z) - kill t (X z) ∈ I := by
        obtain ⟨i,b⟩ := z
        rw [kill_X,kill_X]
        by_cases h : b = a
        · subst b
          by_cases e : i = s a
          · subst i; simp only [lt_self_iff_false,↓reduceIte,ite_eq_left (by simp [t,bump] : s a < t a),
              sub_zero]
            exact self _ _
          rw [show t a = s a+1 by simp [t,bump]]
          split_ifs <;> first | rw [sub_self]; exact I.zero_mem | omega
        rw [show t b = s b by simp [t,bump,h],sub_self]
        exact I.zero_mem
      rw [map_mul,map_mul,show kill s p * kill s (X z) - kill t p * kill t (X z) =
        kill s (X z) * (kill s p - kill t p) + kill t p * (kill s (X z) - kill t (X z)) by ring]
      exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hz)
  intro p hp
  have h : p - kill s p ∈ zeros s := by rw [zero_mem,map_sub,kill_idem,sub_self]
  have q := I.add_mem (le_push _ _ h) (step p)
  rw [sub_add_sub_cancel,show kill t p = 0 from hp,sub_zero] at q
  exact q

def stream (a : α) : PowerSeries (Jets α) := PowerSeries.mk fun k => X (k,a)

def productJet (S : Finset α) (k : ℕ) : Jets α :=
  PowerSeries.coeff k (∏ a ∈ S, stream a)

theorem jet_head (s : α → ℕ) (S : Finset α) :
    productJet S (∑ a ∈ S, s a) - ∏ a ∈ S, (X (s a,a) : Jets α) ∈ zeros s := by
  let f := (kill s).toRingHom
  let g (a : α) : PowerSeries (Jets α) := PowerSeries.mk fun k => X (k+s a,a)
  have h (a : α) : PowerSeries.map f (stream a) = PowerSeries.X ^ s a * g a := by
    apply PowerSeries.ext
    intro m
    rw [PowerSeries.coeff_map,stream,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul']
    change kill s (X (m,a)) = _
    rw [kill_X]
    by_cases e : m < s a
    · rw [ite_eq_left e,ite_eq_right (by omega)]
    rw [ite_eq_right e,ite_eq_left (by omega)]
    unfold g
    rw [PowerSeries.coeff_mk,Nat.sub_add_cancel (by omega)]
  rw [zero_mem,map_sub,sub_eq_zero,map_prod]
  simp only [kill_X,lt_self_iff_false,↓reduceIte]
  change f (PowerSeries.coeff _ _) = _
  rw [← PowerSeries.coeff_map,map_prod]
  simp_rw [h]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,PowerSeries.coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff,map_prod]
  apply Finset.prod_congr rfl
  intro a _
  unfold g
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_mk,zero_add]

variable [DecidableEq β]
def slots : List β → (β → ℕ) → List (β × ℕ)
  | [], _ => []
  | i::l, u => (i,u i)::slots l (bump u i)

variable (B : β → Finset α) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))

include dis in
theorem regular_slots (l : List β) (s : α → ℕ) (u : β → ℕ)
    (hu : ∀ i, u i = ∑ a ∈ B i, s a) :
    sequence (zeros s) ((slots l u).map (fun z => productJet (B z.1) z.2)) := by
  induction l generalizing s u with
  | nil => trivial
  | cons i l ih =>
    rw [slots,List.map_cons]
    apply sequence.congr (show productJet (B i) (u i) - ∏ a ∈ B i, (X (s a,a) : Jets α) ∈ zeros s
      from by rw [hu i]; exact jet_head s _)
    apply sequence.prod
    intro a ha
    rw [sequence,zeros_push]
    refine ⟨variable_regular s a, ih (bump s a) (bump u i) ?_⟩
    intro j
    simp only [bump,Finset.sum_add_distrib,hu,Finset.sum_ite_eq']
    by_cases e : j = i
    · subst j; simp [ha]
    have ne : a ∉ B j := fun h => Finset.disjoint_left.mp (dis j i e) h ha
    simp [e,ne]

include dis in
theorem regular_jets (l : List β) :
    sequence ⊥ ((slots l 0).map (fun z => productJet (B z.1) z.2)) := by
  rw [← zeros_nil]
  exact regular_slots B dis l 0 0 (by simp)
end ArcSeq
end

noncomputable section
namespace ArcSeq

variable {B α ι δ : Type} [CommRing B] [Algebra ℂ B]

def prodList (z : α → B) (m : α → ℕ) (l : List α) : B :=
  (l.map fun i => z i ^ (m i)).prod

def baseIndependent (J : Ideal B) (v : ι → B) : Prop :=
  ∀ (δ : Type) (S : Finset δ) (b : δ → ι) (c : δ → ℂ), Set.InjOn b S →
    ∑ i ∈ S, c i • v (b i) ∈ J → ∀ i ∈ S, c i = 0

theorem slice_coeff (I : Ideal B) (x : B) (hx : regular I x)
    (S : Finset δ) (m : δ → ℕ) (c : δ → ℂ) (f : δ → B)
    (h : ∑ i ∈ S, c i • (x ^ m i * f i) ∈ I)
    (hp : ∀ k, ∑ i ∈ S.filter (fun i => m i = k), c i • f i ∈ push I x →
      ∀ i ∈ S, m i = k → c i = 0) :
    ∀ i ∈ S, c i = 0 := by
  classical
  let g (k : ℕ) (i : δ) := c i • (x ^ (m i - k) * f i)
  have aux (k : ℕ) : ∑ i ∈ S, g k i ∈ I ∧ ∀ i ∈ S, m i < k → c i = 0 := by
    induction k with
    | zero =>
      exact ⟨by simpa [g] using h,by intros; omega⟩
    | succ k ih =>
      have z : ∀ i ∈ S, m i = k → c i = 0 := by
        apply hp
        have hh := le_push I x ih.1
        rw [← S.sum_filter_add_sum_filter_not (fun i => m i = k)] at hh
        have hc : ∑ i ∈ S.filter (fun i => ¬m i = k), g k i ∈ push I x := by
          apply Submodule.sum_mem
          intro i hi
          obtain ⟨hi,t⟩ := Finset.mem_filter.mp hi
          by_cases e : m i < k
          · rw [show g k i = 0 by simp [g,ih.2 i hi e]]; exact Ideal.zero_mem _
          have eq : g k i = x * g (k+1) i := by
            unfold g
            rw [mul_smul_comm,← mul_assoc,← pow_succ',show m i - (k+1) + 1 = m i - k by omega]
          rw [eq,mul_comm]
          exact Ideal.mul_mem_left _ _ (self I x)
        have t := Ideal.sub_mem _ hh hc
        rw [add_sub_cancel_right] at t
        convert t using 1
        apply Finset.sum_congr rfl
        intro i hi
        simp [g,(Finset.mem_filter.mp hi).2]
      have e (i) (hi : i ∈ S) (t : m i < k+1) : c i = 0 := by
        rcases (show m i ≤ k by omega).eq_or_lt with a|a
        · exact z _ hi a
        exact ih.2 _ hi a
      refine ⟨hx _ ?_,e⟩
      rw [Finset.mul_sum]
      have eq (i) (hi : i ∈ S) : x * g (k+1) i = g k i := by
        by_cases t : m i < k+1
        · simp [g,e _ hi t]
        unfold g
        rw [mul_smul_comm,← mul_assoc,← pow_succ',show m i - (k+1) + 1 = m i - k by omega]
      rw [Finset.sum_congr rfl eq]
      exact ih.1
  exact fun i hi => (aux (m i+1)).2 i hi (by omega)

theorem seq_independent {J : Ideal B} {v : ι → B} (hv : baseIndependent J v) (z : α → B)
    (l : List α) (hz : ∀ i ∈ l, z i ∈ J) (I : Ideal B) (hIJ : I ≤ J)
    (hl : sequence I (l.map z)) (S : Finset δ) (b : δ → ι) (e : δ → α → ℕ) (c : δ → ℂ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, b i = b j → (∀ a ∈ l, e i a = e j a) → i = j)
    (h : ∑ i ∈ S, c i • (prodList z (e i) l * v (b i)) ∈ I) :
    ∀ i ∈ S, c i = 0 := by
  induction l generalizing I S with
  | nil =>
    apply hv δ S b c (fun _ hi _ hj e => sep _ hi _ hj e (by simp))
    apply hIJ
    simpa [prodList] using h
  | cons a l ih =>
    rw [List.map_cons,sequence] at hl
    have hle : push I (z a) ≤ J :=
      sup_le hIJ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hz a List.mem_cons_self)))
    simp only [prodList,List.map_cons,List.prod_cons,mul_assoc] at h
    apply slice_coeff I (z a) hl.1 S (fun i => e i a) c
      (fun i => prodList z (e i) l * v (b i)) h
    intro k hk i hi ei
    refine ih (fun t ht => hz t (List.mem_cons_of_mem _ ht)) _ hle hl.2 _ ?_ hk i (Finset.mem_filter.mpr ⟨hi,ei⟩)
    intro u hu w hw hb he
    obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hw,ew⟩ := Finset.mem_filter.mp hw
    apply sep u hu w hw hb
    intro t ht
    rcases List.mem_cons.mp ht with rfl|q
    · exact eu.trans ew.symm
    exact he t q

end ArcSeq
end

noncomputable section
namespace ArcSeq
variable {α β ι : Type} [DecidableEq β]

theorem slot_min (l : List β) (s : β → ℕ) {z : β × ℕ} (h : z ∈ slots l s) :
    s z.1 ≤ z.2 := by
  induction l generalizing s with
  | nil => cases h
  | cons a l ih =>
    rw [slots] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact le_rfl
    exact le_trans (Nat.le_add_right _ _) (ih (bump s a) h)

theorem slot_nodup (l : List β) (s : β → ℕ) : (slots l s).Nodup := by
  induction l generalizing s with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [slots,List.nodup_cons]
    refine ⟨fun h => ?_,ih _⟩
    have e := slot_min _ _ h
    simp [bump] at e

theorem slot_count (l : List β) (s : β → ℕ) (i : β) (k : ℕ) :
    (i,k) ∈ slots l s ↔ s i ≤ k ∧ k < s i + l.count i := by
  induction l generalizing s with
  | nil => simp [slots]
  | cons a l ih =>
    rw [slots,List.mem_cons,ih,List.count_cons]
    by_cases h : i = a
    · subst i; simp [bump]; omega
    simp [bump,h,Ne.symm h]

theorem covers (S : Finset (β × ℕ)) : ∃ l : List β, ∀ z ∈ S, z ∈ slots l 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert z S _ ih =>
    obtain ⟨i,k⟩ := z
    obtain ⟨l,hl⟩ := ih
    refine ⟨l ++ List.replicate (k+1) i,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · rw [slot_count,List.count_append,List.count_replicate]
      simp; omega
    obtain ⟨j,r⟩ := z
    have e := (slot_count _ _ _ _).mp (hl _ h)
    rw [slot_count,List.count_append]
    omega

def exhaustiveSeq {A : Type} [CommRing A] (y : α → A) :=
  ∀ s : Finset α, ∃ l : List α, (∀ i ∈ s, i ∈ l) ∧ l.Nodup ∧ sequence ⊥ (l.map y)

def blocks (B : β → Finset α) (z : β × ℕ) : Jets α := productJet (B z.1) z.2


theorem blocks_reg (B : β → Finset α) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    exhaustiveSeq (blocks B) := by
  classical
  intro S
  obtain ⟨l,h⟩ := covers S
  exact ⟨_,h,slot_nodup l 0,regular_jets B dis l⟩

variable {A : Type} [CommRing A] [Algebra ℂ A]

def wordProd (y : α → A) (m : α →₀ ℕ) := m.prod fun i k => y i ^ k
def words (y : α → A) (v : ι → A) (z : (α →₀ ℕ) × ι) := wordProd y z.1 * v z.2

theorem prodList_eq {l : List α} (hl : l.Nodup) (y : α → A) (m : α →₀ ℕ)
    (h : ∀ i ∈ m.support, i ∈ l) : prodList y m l = wordProd y m := by
  classical
  unfold prodList wordProd Finsupp.prod
  rw [← List.prod_toFinset _ hl]
  symm
  apply Finset.prod_subset (fun i hi => List.mem_toFinset.mpr (h i hi))
  intro i _ hi
  simp only [Finsupp.notMem_support_iff.mp hi,pow_zero]

theorem independent {y : α → A} {v : ι → A} (hy : exhaustiveSeq y)
    (hv : baseIndependent (Ideal.span (Set.range y)) v) :
    LinearIndependent ℂ (words y v) := by
  classical
  rw [linearIndependent_iff']
  intro S c hc
  obtain ⟨l,hl,hn,hr⟩ := hy (S.biUnion fun z => z.1.support)
  have all_in (z : (α →₀ ℕ) × ι) (hz : z ∈ S) (i) (hi : i ∈ z.1.support) : i ∈ l :=
    hl i (Finset.mem_biUnion.mpr ⟨z,hz,hi⟩)
  refine seq_independent hv y l (fun i _ => Ideal.subset_span ⟨i,rfl⟩) ⊥ bot_le hr S
    Prod.snd (fun i => i.1) c ?_ ?_
  · intro i hi j hj b e
    refine Prod.ext ?_ b
    ext t
    by_cases h : t ∈ l
    · exact e _ h
    rw [Finsupp.notMem_support_iff.mp (mt (all_in i hi _) h),
      Finsupp.notMem_support_iff.mp (mt (all_in j hj _) h)]
  rw [Submodule.mem_bot,← hc]
  apply Finset.sum_congr rfl
  intro z hz
  rw [prodList_eq hn y _ (all_in z hz)]
  rfl

end ArcSeq
end

noncomputable section
namespace ArcSeq
open MvPolynomial
variable {σ α ι : Type}

abbrev Pol (σ : Type) := MvPolynomial σ ℂ
def mono (m : σ →₀ ℕ) : Pol σ := monomial m 1

theorem base_exists (J : Ideal (Pol σ)) :
    ∃ (ι : Type) (a : ι → σ →₀ ℕ), baseIndependent J (mono ∘ a) ∧
      ∀ p, ∃ q ∈ Submodule.span ℂ (Set.range (mono ∘ a)), p-q ∈ J := by
  classical
  let K := J.restrictScalars ℂ
  let F := K.mkQ
  obtain ⟨ι,a,_,he,hi⟩ := exists_linearIndependent' ℂ (F ∘ mono)
  refine ⟨ι,a,?_,?_⟩
  · intro δ S b c hb h i hi'
    let u : S → ι := fun j => b j.val
    have hu : Function.Injective u := fun j k eq => Subtype.ext (hb j.property k.property eq)
    have hh := (linearIndependent_iff'.mp (hi.comp u hu)) Finset.univ (fun j : S => c j.val)
    apply hh _ ⟨i,hi'⟩ (Finset.mem_univ _)
    have e : F (∑ i ∈ S, c i • (mono ∘ a) (b i)) = 0 :=
      Submodule.Quotient.mk_eq_zero K |>.mpr h
    rw [map_sum] at e
    simp only [map_smul] at e
    rw [← Finset.sum_attach] at e
    exact e
  intro p
  have hp : F p ∈ Submodule.span ℂ (Set.range (F ∘ mono)) := by
    induction p using MvPolynomial.induction_on' with
    | add _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
    | monomial m c =>
      have h : monomial m c = c • mono m := by simp [mono,smul_monomial]
      rw [h,map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩)
  rw [← he] at hp
  have hm : F p ∈ (Submodule.span ℂ (Set.range (mono ∘ a))).map F := by
    rw [Submodule.map_span,← Set.range_comp]
    exact hp
  obtain ⟨q,hq,e⟩ := hm
  refine ⟨q,hq,?_⟩
  change p-q ∈ K
  rw [← Submodule.Quotient.mk_eq_zero]
  change F (p-q) = 0
  rw [map_sub,e,sub_self]

theorem word_zero {B : Type} [CommRing B] (y : α → B) : wordProd y 0 = 1 := by
  simp [wordProd]

theorem word_succ {B : Type} [CommRing B] (y : α → B) (m : α →₀ ℕ) (i : α) :
    wordProd y (Finsupp.single i 1 + m) = y i * wordProd y m := by
  unfold wordProd
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun a b c => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _),pow_one]

theorem component_times {q : Pol σ} {d : ℕ} (h : q.IsHomogeneous d) (p : Pol σ) (k : ℕ) :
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

variable (y : α → Pol σ) (a : ι → σ →₀ ℕ)

def hull : Submodule ℂ (Pol σ) := Submodule.span ℂ (Set.range (words y (mono ∘ a)))

theorem hull_mul (i : α) {p : Pol σ} (hp : p ∈ hull y a) : y i * p ∈ hull y a := by
  unfold hull at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨m,j⟩,rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨(Finsupp.single i 1 + m,j),by simp only [words,word_succ,mul_assoc]⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ b c => rw [mul_add]; exact Submodule.add_mem _ b c
  | smul c _ _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b

theorem hull_mono (k : ℕ) {p : Pol σ} (hp : p ∈ Submodule.span ℂ (Set.range (mono ∘ a))) :
    homogeneousComponent k p ∈ hull y a := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    change homogeneousComponent k (monomial (a j) 1) ∈ _
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial (d := a j) (1:ℂ) rfl)]
    split
    · apply Submodule.subset_span
      exact ⟨(0,j),by simp [words,word_zero,mono]⟩
    exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ b c => rw [map_add]; exact Submodule.add_mem _ b c
  | smul c _ _ b => rw [map_smul]; exact Submodule.smul_mem _ _ b

theorem spans (hy : ∀ i, ∃ d : ℕ, 0 < d ∧ (y i).IsHomogeneous d)
    (base : ∀ p, ∃ q ∈ Submodule.span ℂ (Set.range (mono ∘ a)), p-q ∈ Ideal.span (Set.range y)) :
    hull y a = ⊤ := by
  have all (k : ℕ) (p : Pol σ) : homogeneousComponent k p ∈ hull y a := by
    induction k using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      have hi (t) (ht : t ∈ Ideal.span (Set.range y)) :
          ∀ r, homogeneousComponent k (r*t) ∈ hull y a := by
        change t ∈ Submodule.span (Pol σ) (Set.range y) at ht
        induction ht using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨i,rfl⟩ := h
          obtain ⟨d,hd,e⟩ := hy i
          intro r
          rw [mul_comm,component_times e]
          split
          · exact hull_mul _ _ _ (ih _ (by omega) _)
          exact Submodule.zero_mem _
        | zero => intro r; rw [mul_zero,map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ b c => intro r; rw [mul_add,map_add]; exact Submodule.add_mem _ (b _) (c _)
        | smul c _ _ b => intro r; rw [smul_eq_mul,← mul_assoc]; exact b _
      obtain ⟨q,hq,e⟩ := base p
      have h := hi (p-q) e 1
      rw [one_mul,map_sub] at h
      have q' := Submodule.add_mem _ h (hull_mono y a k hq)
      rwa [sub_add_cancel] at q'
  apply top_unique
  intro p _
  rw [← sum_homogeneousComponent p]
  exact Submodule.sum_mem _ (fun _ _ => all _ _)

theorem basis_of_regular (hy : ∀ i, ∃ d : ℕ, 0 < d ∧ (y i).IsHomogeneous d)
    (h : exhaustiveSeq y) :
    ∃ (ι : Type) (a : ι → σ →₀ ℕ), LinearIndependent ℂ (words y (mono ∘ a)) ∧ hull y a = ⊤ := by
  obtain ⟨ι,b,hb,he⟩ := base_exists (Ideal.span (Set.range y))
  exact ⟨ι,b,independent h hb,spans y b hy he⟩
end ArcSeq
end

/- Transfer of a homogeneous basis by leading terms. -/

noncomputable section
namespace ArcSeq
open MvPolynomial
variable {σ α β : Type} {w : σ → ℕ} {d e : ℕ} {p q u v : Pol σ}

def leading (w : σ → ℕ) (d : ℕ) (p q : Pol σ) : Prop :=
  ∀ j, d ≤ j → weightedHomogeneousComponent w j p = if j = d then q else 0

theorem leading.top (h : leading w d p q) : weightedHomogeneousComponent w d p = q := by
  rw [h _ le_rfl,ite_eq_left rfl]

theorem leading.hom (h : leading w d p q) : q.IsWeightedHomogeneous w d := by
  rw [← h.top]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem leading.refl (h : p.IsWeightedHomogeneous w d) : leading w d p p := by
  intro j _
  rw [weightedHomogeneousComponent_of_mem h]

theorem leading.zero (w : σ → ℕ) (d : ℕ) : leading w d 0 0 :=
  leading.refl (isWeightedHomogeneous_zero _ _ _)

theorem leading.less (h : leading w d p q) (he : d < e) : leading w e p 0 := by
  intro j hj
  rw [h _ (by omega),ite_eq_right (by omega),ite_self]

theorem leading.add (h : leading w d p q) (g : leading w d u v) :
    leading w d (p+u) (q+v) := by
  intro j hj
  rw [map_add,h j hj,g j hj]
  split <;> simp

theorem leading.smul (h : leading w d p q) (c : ℂ) : leading w d (c • p) (c • q) := by
  intro j hj
  rw [map_smul,h j hj]
  split <;> simp

theorem leading.sum {s : Finset α} {p q : α → Pol σ} (h : ∀ a ∈ s, leading w d (p a) (q a)) :
    leading w d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using leading.zero w d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem leading.one_term {s : Finset α} {f : α → Pol σ} {i : α} (hi : i ∈ s)
    (h : leading w d (f i) q) (rest : ∀ j ∈ s, j ≠ i → leading w d (f j) 0) :
    leading w d (∑ i ∈ s, f i) q := by
  classical
  rw [← Finset.add_sum_erase _ f hi]
  have he := leading.sum (s := s.erase i) (p := f) (q := fun _ => 0)
    (fun j hj => rest _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  simpa using h.add he

theorem leading.mul (h : leading w d p q) (g : leading w e u v) :
    leading w (d+e) (p*u) (q*v) := by
  classical
  have decomp (r : Pol σ) (k : ℕ) (t : Pol σ) (hr : leading w k r t) :
      (∑ i ∈ Finset.range (k+1), weightedHomogeneousComponent w i r) = r := by
    have t : ∑ᶠ i, weightedHomogeneousComponent w i r = r := sum_weightedHomogeneousComponent w r
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k+1)) (by
      intro i hi
      change weightedHomogeneousComponent w i r ≠ 0 at hi
      apply Finset.mem_range.mpr
      by_contra e
      rw [hr _ (by omega),ite_eq_right (by omega)] at hi
      contradiction)] at t
    exact t
  intro j hj
  have E : p*u = ∑ i ∈ Finset.range (d+1), ∑ k ∈ Finset.range (e+1),
      weightedHomogeneousComponent w i p * weightedHomogeneousComponent w k u := by
    simp_rw [← Finset.mul_sum,decomp u e v g,← Finset.sum_mul,decomp p d q h]
  rw [E,map_sum,Finset.sum_eq_single d]
  · rw [map_sum,Finset.sum_eq_single e]
    · rw [weightedHomogeneousComponent_of_mem
        ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul
          (weightedHomogeneousComponent_isWeightedHomogeneous _ _)),h.top,g.top]
    · intro k hk kne
      rw [weightedHomogeneousComponent_of_mem
        ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul
          (weightedHomogeneousComponent_isWeightedHomogeneous _ _)),ite_eq_right (by
            have := Finset.mem_range.mp hk; omega)]
    simp
  · intro i hi ine
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [weightedHomogeneousComponent_of_mem
        ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul
          (weightedHomogeneousComponent_isWeightedHomogeneous _ _)),ite_eq_right (by
            have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hi; omega)]
  simp

theorem leading.prod {s : Finset α} {p q : α → Pol σ} {d : α → ℕ}
    (h : ∀ a ∈ s, leading w (d a) (p a) (q a)) :
    leading w (∑ i ∈ s, d i) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using leading.refl (isWeightedHomogeneous_one ℂ w)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem leading.pow (h : leading w d p q) (k : ℕ) : leading w (k*d) (p^k) (q^k) := by
  induction k with
  | zero => simpa using leading.refl (isWeightedHomogeneous_one ℂ w)
  | succ k a => rw [pow_succ,pow_succ,Nat.succ_mul]; exact a.mul h

def cost (d : α → ℕ) (m : α →₀ ℕ) := ∑ i ∈ m.support, m i * d i

theorem leading.words {x y : α → Pol σ} {d : α → ℕ} (h : ∀ i, leading w (d i) (x i) (y i))
    (a : β → σ →₀ ℕ) (z : (α →₀ ℕ) × β) :
    leading w (cost d z.1 + Finsupp.weight w (a z.2))
      (ArcSeq.words x (mono ∘ a) z) (ArcSeq.words y (mono ∘ a) z) := by
  apply leading.mul
  · exact leading.prod (s := z.1.support) (d := fun i => z.1 i * d i)
      (p := fun i => x i ^ z.1 i) (q := fun i => y i ^ z.1 i) (fun i _ => (h i).pow _)
  exact leading.refl (isWeightedHomogeneous_monomial _ _ _ rfl)

end ArcSeq
end

noncomputable section
namespace ArcSeq
open MvPolynomial
variable {σ α β : Type} {w : σ → ℕ} {x y : α → Pol σ} {d : α → ℕ}
variable (h : ∀ i, leading w (d i) (x i) (y i))

include h in
theorem independent_leading (hi : LinearIndependent ℂ y) : LinearIndependent ℂ x := by
  classical
  rw [linearIndependent_iff']
  intro S c hc i hi'
  let T := S.filter fun j => c j ≠ 0
  by_contra ne
  have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi',ne⟩⟩
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image T d ht
  let U := T.filter fun j => d j = d a
  have hu : ∑ j ∈ U, c j • y j = 0 := by
    have hz : ∑ j ∈ T, c j • x j = 0 := by
      unfold T
      rw [Finset.sum_filter_of_ne (by intro j _ hg h0; exact hg (by rw [h0,zero_smul]))]
      exact hc
    have g := congrArg (weightedHomogeneousComponent w (d a)) hz
    rw [map_sum,map_zero] at g
    rw [← g]
    unfold U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul,h j _ (hm j hj)]
    by_cases e : d j = d a
    · simp [e]
    simp [e,Ne.symm e]
  exact (Finset.mem_filter.mp ha).2
    (linearIndependent_iff'.mp hi U c hu a (Finset.mem_filter.mpr ⟨ha,rfl⟩))

include h in
theorem spans_leading (hy : Submodule.span ℂ (Set.range y) = ⊤) :
    Submodule.span ℂ (Set.range x) = ⊤ := by
  let U := Submodule.span ℂ (Set.range x)
  have e (k : ℕ) (p : Pol σ) (hp : p.IsWeightedHomogeneous w k) : p ∈ U := by
    induction k using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      have low (t : Pol σ) (ht : leading w k t 0) : t ∈ U := by
        have a : ∑ᶠ j, weightedHomogeneousComponent w j t = t := sum_weightedHomogeneousComponent w t
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range k) (by
          intro j hj
          change weightedHomogeneousComponent w j t ≠ 0 at hj
          apply Finset.mem_range.mpr
          by_contra g
          rw [ht _ (by omega),ite_self] at hj
          contradiction)] at a
        rw [← a]
        exact U.sum_mem fun j hj => ih j (Finset.mem_range.mp hj) _
          (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      have hT (q : Pol σ) (hq : q ∈ Submodule.span ℂ (Set.range y)) :
          weightedHomogeneousComponent w k q ∈ U := by
        induction hq using Submodule.span_induction with
        | mem _ g =>
          obtain ⟨i,rfl⟩ := g
          rw [weightedHomogeneousComponent_of_mem (h i).hom]
          split
          · rename_i eq
            have t := h i
            rw [← eq] at t
            have ht : leading w k (x i - y i) 0 := by
              intro j hj
              rw [map_sub,t j hj,weightedHomogeneousComponent_of_mem t.hom,sub_self,ite_self]
            have u := U.sub_mem (Submodule.subset_span (Set.mem_range_self i)) (low _ ht)
            rwa [sub_sub_cancel] at u
          exact U.zero_mem
        | zero => rw [map_zero]; exact U.zero_mem
        | add _ _ _ _ a b => rw [map_add]; exact U.add_mem a b
        | smul c _ _ a => rw [map_smul]; exact U.smul_mem c a
      have u := hT p (by rw [hy]; trivial)
      rwa [weightedHomogeneousComponent_eq_self hp] at u
  apply top_unique
  intro p _
  have a : ∑ᶠ j, weightedHomogeneousComponent w j p = p := sum_weightedHomogeneousComponent w p
  classical
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)] at a
  rw [← a]
  exact U.sum_mem fun i _ => e i _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)

include h in
theorem deformation (hy : ∀ i, ∃ m : ℕ, 0 < m ∧ (y i).IsHomogeneous m)
    (hr : exhaustiveSeq y) :
    ∃ (ι : Type) (a : ι → σ →₀ ℕ), LinearIndependent ℂ (words x (mono ∘ a)) ∧ hull x a = ⊤ := by
  obtain ⟨ι,a,hi,hs⟩ := basis_of_regular y hy hr
  exact ⟨ι,a,independent_leading (leading.words h a) hi,spans_leading (leading.words h a) hs⟩

theorem jet_degree {S : Finset α} (k : ℕ) : (productJet S k).IsHomogeneous S.card := by
  classical
  rw [productJet,PowerSeries.coeff_prod]
  apply IsHomogeneous.sum
  intro l _
  simp only [stream,PowerSeries.coeff_mk]
  simpa using (IsHomogeneous.prod S (fun a => (X (l a,a) : Jets α)) (fun _ => 1)
    (fun _ _ => isHomogeneous_X _ _))

theorem blocks_basis (B : β → Finset σ) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ne : ∀ i, (B i).Nonempty) {x : β × ℕ → Jets σ} {w : ℕ × σ → ℕ} {d : β × ℕ → ℕ}
    (t : ∀ i, leading w (d i) (x i) (blocks B i)) :
    ∃ (ι : Type) (a : ι → (ℕ × σ) →₀ ℕ), LinearIndependent ℂ (words x (mono ∘ a)) ∧ hull x a = ⊤ := by
  classical
  exact deformation t (fun z => ⟨_,Finset.card_pos.mpr (ne z.1),jet_degree z.2⟩) (blocks_reg B dis)
end ArcSeq
end

/- Leading terms of the sums of principal minors. -/

noncomputable section
namespace ArcSeq
open MvPolynomial Finset
variable {n d : ℕ}
abbrev Grid (n : ℕ) := Fin n × Fin n
abbrev RingM (n : ℕ) := Jets (Grid n)
abbrev MatS (n : ℕ) := Matrix (Fin n) (Fin n) (PowerSeries (RingM n))

def wt (z : ℕ × Grid n) := rankWeight n (z.2.1.val+z.2.2.val)
def highWt (n d : ℕ) := d * rankWeight n (d-1)

def qvar (z : ℕ × Grid n) : RingM n :=
  if z.2.1.val = 0 ∧ z.2.2.val = 0 then
    -∑ a : Fin n, (if a.val = 0 then 0 else X (z.1,a,a))
  else X z

def flatVar (z : ℕ × Grid n) : RingM n :=
  if z.2.1.val = 0 ∧ z.2.2.val = 0 then 0 else X z

def matQ (n : ℕ) : MatS n := Matrix.of fun a b => PowerSeries.mk fun k => qvar (k,a,b)
def matF (n : ℕ) : MatS n := Matrix.of fun a b => PowerSeries.mk fun k => flatVar (k,a,b)

def border (h : d ≤ n) : Finset (Grid n) :=
  univ.image (fun i : first n d => ((opposite h i).val,i.val))

theorem border_nonempty (h : d ≤ n) (hd : 0 < d) : (border h).Nonempty := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (first n d).card by rw [first_card h]; exact hd)
  exact ⟨_,mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩⟩

theorem border_val (h : d ≤ n) (x : Grid n) (hx : x ∈ border h) :
    x.1.val + x.2.val = d-1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact opposite_eq h i

theorem qtop (z : ℕ × Grid n) : leading wt (wt z) (qvar z) (flatVar z) := by
  rw [qvar,flatVar]
  split
  · rename_i h
    have e (a : Fin n) : leading wt (wt z) (if a.val = 0 then 0 else X (z.1,a,a)) (0 : RingM n) := by
      split
      · exact leading.zero _ _
      rename_i ha
      apply (leading.refl (isWeightedHomogeneous_X ℂ wt (z.1,a,a))).less
      simp only [wt,rankWeight,h.1,h.2,add_zero,zero_pow (by decide : 2 ≠ 0),Nat.sub_zero]
      exact Nat.sub_lt (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have g := leading.sum (s := univ) (p := fun a : Fin n => if a.val = 0 then 0 else X (z.1,a,a))
      (q := fun _ => 0) (fun a _ => e a)
    simpa using g.smul (-1)
  exact leading.refl (isWeightedHomogeneous_X ℂ wt _)

def term (M : MatS n) (s : Finset (Fin n)) (π : Equiv.Perm s) :=
  ∏ i : s, M (π i).val i.val

def deg (s : Finset (Fin n)) (π : Equiv.Perm s) :=
  ∑ i : s, rankWeight n ((π i).val.val + i.val.val)

theorem term_top (s : Finset (Fin n)) (π : Equiv.Perm s) (k : ℕ) :
    leading wt (deg s π) (PowerSeries.coeff k (term (matQ n) s π))
      (PowerSeries.coeff k (term (matF n) s π)) := by
  simp only [term,PowerSeries.coeff_prod,matQ,matF,Matrix.of_apply,PowerSeries.coeff_mk]
  apply leading.sum
  intro l _
  apply leading.prod (d := fun i : s => rankWeight n ((π i).val.val + i.val.val))
  intro i _
  exact qtop (l i,(π i).val,i.val)

theorem anti_term (h : d ≤ n) (hd : 2 ≤ d) (k : ℕ) :
    leading wt (highWt n d) (PowerSeries.coeff k (term (matQ n) _ (opposite h)))
      (productJet (border h) k) := by
  have e : deg (first n d) (opposite h) = highWt n d := by
    simp only [deg,opposite_eq,Finset.sum_const,card_univ,Fintype.card_coe,first_card h,
      smul_eq_mul,highWt]
  have he : term (matF n) _ (opposite h) = ∏ z ∈ border h, stream z := by
    unfold term border
    rw [prod_image]
    · apply prod_congr rfl
      intro i _
      have hi := opposite_eq h i
      apply PowerSeries.ext
      intro j
      simp only [matF,Matrix.of_apply,stream,PowerSeries.coeff_mk,flatVar,ite_eq_right
        (by omega : ¬ ((opposite h i).val.val = 0 ∧ i.val.val = 0))]
    intro i _ j _ eq
    exact Subtype.ext (congrArg Prod.snd eq)
  have g := term_top _ (opposite h) k
  rw [e,he] at g
  exact g

def minor (M : MatS n) (s : Finset (Fin n)) := (M.submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det
def coeffMin (M : MatS n) (d k : ℕ) := PowerSeries.coeff k (∑ s ∈ univ.powersetCard d, minor M s)
def signed {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) : ℂ :=
  ((Equiv.Perm.sign π).val : ℂ)

theorem signed_ne {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) : signed π ≠ 0 := by
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

theorem minor_exp (M : MatS n) (s : Finset (Fin n)) (k : ℕ) :
    PowerSeries.coeff k (minor M s) = ∑ π : Equiv.Perm s, signed π • PowerSeries.coeff k (term M s π) := by
  rw [minor,Matrix.det_apply,map_sum]
  apply sum_congr rfl
  intro π _
  change PowerSeries.coeff k (Equiv.Perm.sign π • term M s π) = _
  rw [Units.smul_def,map_zsmul,signed,Int.cast_smul_eq_zsmul]

theorem minor_else (s : Finset (Fin n)) (hs : s.card = d) (π : Equiv.Perm s) (k : ℕ)
    (hne : ¬ ∀ i : s, (π i).val.val + i.val.val = d-1) :
    leading wt (highWt n d) (signed π • PowerSeries.coeff k (term (matQ n) s π)) 0 := by
  exact ((term_top s π k).smul (signed π)).less (anti_strict s hs π hne)

def minorGen (h : d ≤ n) (k : ℕ) :=
  (signed (opposite h))⁻¹ • coeffMin (matQ n) d k

theorem minor_initial (h : d ≤ n) (hd : 2 ≤ d) (k : ℕ) :
    leading wt (highWt n d) (minorGen h k) (productJet (border h) k) := by
  have m : leading wt (highWt n d) (coeffMin (matQ n) d k)
      (signed (opposite h) • productJet (border h) k) := by
    rw [coeffMin,map_sum]
    have hi : first n d ∈ univ.powersetCard d :=
      mem_powersetCard.mpr ⟨subset_univ _,first_card h⟩
    apply leading.one_term hi
    · rw [minor_exp]
      apply leading.one_term (mem_univ (opposite h))
      · exact (anti_term h hd k).smul _
      intro π _ ne
      apply minor_else _ (first_card h)
      intro e
      apply ne
      apply Equiv.ext
      intro i
      have a := e i
      have b := opposite_eq h i
      exact Subtype.ext (Fin.ext (by omega))
    intro s hs ne
    rw [minor_exp]
    have hc := (mem_powersetCard.mp hs).2
    have e (π : Equiv.Perm s) := minor_else s hc π k
      (fun t => ne (first_unique h s hc π (by omega) t))
    simpa only [Finset.sum_const_zero] using
      (leading.sum (s := univ) (p := fun π => signed π • PowerSeries.coeff k (term (matQ n) s π))
        (q := fun _ => 0) (fun π _ => e π))
  have g := m.smul (signed (opposite h))⁻¹
  rw [inv_smul_smul₀ (signed_ne _)] at g
  exact g
end ArcSeq
end

noncomputable section
namespace ArcSeq
open Fock MvPolynomial
variable {n : ℕ} {ι : Type}

abbrev Labels (n : ℕ) := Fin (n-1) × ℕ

theorem size_bound (i : Fin (n-1)) : i.val+2 ≤ n := by omega

def minorVars (z : Labels n) : RingM n := minorGen (size_bound z.1) z.2
def label (i : Fin (n-1)) : Finset (Grid n) := border (size_bound i)
def gens : Params n →ₐ[ℂ] R n := aeval minorVars

theorem raw_basis (n : ℕ) :
    ∃ (ι : Type) (a : ι → (ℕ × Grid n) →₀ ℕ), LinearIndependent ℂ (words minorVars (mono ∘ a)) ∧
      hull minorVars a = ⊤ := by
  apply blocks_basis (label (n := n)) _ _ (w := wt) (d := fun z => highWt n (z.1.val+2))
  · exact fun z => minor_initial _ (by omega) _
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro x a b
    have h := border_val (size_bound i) _ a
    have g := border_val (size_bound j) _ b
    omega
  exact fun _ => border_nonempty _ (by omega)

theorem evalMono (z : Labels n →₀ ℕ) : gens (mono z) = wordProd minorVars z := by
  rw [gens,mono,aeval_monomial,map_one,one_mul]; rfl

theorem expandPoly (b : R n) (p : Params n) :
    gens p * b = ∑ m ∈ p.support, p.coeff m • (wordProd minorVars m * b) := by
  calc
    _ = gens (∑ m ∈ p.support, monomial m (p.coeff m)) * b := by rw [← as_sum]
    _ = _ := by
      rw [map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      have h : monomial m (p.coeff m) = p.coeff m • mono m := by simp [mono,smul_monomial]
      rw [h,map_smul,evalMono,smul_mul_assoc]

theorem poly_free {b : ι → R n} (hi : LinearIndependent ℂ (words minorVars b)) :
    Function.Injective (gradedFamily gens b) := by
  classical
  have ker (u : ι →₀ Params n) (h : gradedFamily gens b u = 0) : u = 0 := by
    let S : Finset (Σ _ : ι, Labels n →₀ ℕ) := u.support.sigma fun j => (u j).support
    let f : (Σ _ : ι, Labels n →₀ ℕ) → (Labels n →₀ ℕ) × ι := fun z => (z.2,z.1)
    have hf : Function.Injective f := by
      rintro ⟨i,m⟩ ⟨j,t⟩ eq
      change (m,i) = (t,j) at eq
      cases eq; rfl
    have g : ∑ i ∈ u.support, gens (u i) * b i = 0 := by
      rw [gradedFamily,Finsupp.liftAddHom_apply] at h
      exact h
    let c : (Σ _ : ι, Labels n →₀ ℕ) → ℂ := fun z => (u z.1).coeff z.2
    have e : ∑ z ∈ S, c z • (words minorVars b ∘ f) z = 0 := by
      simp_rw [expandPoly] at g
      rw [Finset.sum_sigma]
      exact g
    have all := linearIndependent_iff'.mp (hi.comp f hf) S c e
    apply Finsupp.ext
    intro i
    by_cases a : i ∈ u.support
    · change u i = 0
      apply MvPolynomial.ext
      intro m
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases t : m ∈ (u i).support
      · exact all ⟨i,m⟩ (Finset.mem_sigma.mpr ⟨a,t⟩)
      exact Finsupp.notMem_support_iff.mp t
    exact Finsupp.notMem_support_iff.mp a
  intro u v h
  exact sub_eq_zero.mp (ker (u-v) (by rw [map_sub,h,sub_self]))

theorem poly_span {b : ι → R n} (hs : Submodule.span ℂ (Set.range (words minorVars b)) = ⊤) :
    Function.Surjective (gradedFamily gens b) := by
  intro p
  have h : p ∈ Submodule.span ℂ (Set.range (words minorVars b)) := by rw [hs]; trivial
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨m,i⟩,rfl⟩ := h
    exact ⟨Finsupp.single i (mono m),by rw [graded_single,evalMono]; rfl⟩
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ _ _ a b =>
    obtain ⟨u,rfl⟩ := a
    obtain ⟨v,rfl⟩ := b
    exact ⟨u+v,map_add _ _ _⟩
  | smul c _ _ a =>
    obtain ⟨u,rfl⟩ := a
    exact ⟨algebraMap ℂ (Params n) c • u,by rw [graded_action,AlgHom.commutes,← Algebra.smul_def]⟩

theorem gl_basis (n : ℕ) :
    ∃ (ι : Type) (a : ι → (ℕ × Grid n) →₀ ℕ), Function.Bijective (gradedFamily gens (mono ∘ a)) := by
  obtain ⟨ι,a,hi,hs⟩ := raw_basis n
  exact ⟨ι,a,poly_free hi,poly_span hs⟩

end ArcSeq
end

/- Projection from all matrices to the traceless coordinates. -/

noncomputable section
namespace ArcSeq
open MvPolynomial Fock Critical83

variable {n : ℕ} (hn : 2 ≤ n)

def reset : R n →ₐ[ℂ] R n := aeval flatVar
def fill : R n →ₐ[ℂ] R n := aeval qvar
def minors (hn : 2 ≤ n) : Params n →ₐ[ℂ] R n := (project hn).comp gens

theorem mapEq {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (M : Matrix (Fin n) (Fin n) (PowerSeries B)) (d k : ℕ) :
    let g := PowerSeries.map f
    f (PowerSeries.coeff k (∑ s ∈ Finset.univ.powersetCard d,
      (M.submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det)) =
    PowerSeries.coeff k (∑ s ∈ Finset.univ.powersetCard d,
      ((M.map g).submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det) := by
  dsimp only
  rw [← PowerSeries.coeff_map,map_sum]
  simp only [RingHom.map_det_submatrix]

theorem diagonal (r : ℕ) : ∑ i : Fin n, lin r (E hn i i) = 0 := by
  have e : (∑ i : Fin n, e i i) = 1 := by
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single i]
    · simp [e,Matrix.single_apply,Matrix.one_apply]
    · intro b _ hb; simp [e,hb]
    simp
  have hz : proj hn (1 : mat n) = 0 := by
    apply Subtype.ext
    change (1:mat n) - (Matrix.trace (1:mat n)*(n:ℂ)⁻¹) • (1:mat n) = 0
    rw [Matrix.trace_one,Fintype.card_fin,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),one_smul,sub_self]
  unfold E
  rw [← map_sum,← map_sum,e,hz,map_zero]

theorem sum_split {B : Type} [AddCommGroup B] (f : Fin n → B) (a : Fin n) (ha : a.val = 0) :
    (∑ i, f i) = f a + ∑ i, (if i.val = 0 then 0 else f i) := by
  have g : (∑ i : Fin n, if i.val = 0 then f i else 0) = f a := by
    rw [Finset.sum_eq_single a,ite_eq_left ha]
    · intro j _ h; rw [ite_eq_right (by omega)]
    simp
  conv_rhs => lhs; rw [← g]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by split <;> simp)

theorem project_q (z : Idx n) : project hn (qvar z) = lin z.1 (E hn z.2.1 z.2.2) := by
  obtain ⟨r,a,b⟩ := z
  rw [qvar]
  dsimp only
  split
  · rename_i h
    have eq : a = b := by omega
    subst b
    have g := diagonal hn r
    rw [sum_split _ a h.1] at g
    simp only [map_neg,map_sum,apply_ite (project hn),map_zero,project_X]
    exact (eq_neg_of_add_eq_zero_left g).symm
  exact project_X hn r a b

theorem pf (p : R n) : project hn (fill p) = project hn p := by
  have e : (project hn).comp fill = project hn := by
    apply MvPolynomial.algHom_ext
    rintro ⟨r,a,b⟩
    rw [AlgHom.comp_apply,fill,aeval_X,project_q,project_X]
  exact DFunLike.congr_fun e p

theorem fill_diag (r : ℕ) : ∑ i : Fin n, qvar (r,i,i) = 0 := by
  by_cases h : Nonempty (Fin n)
  · let o : Fin n := ⟨0,by obtain ⟨a⟩ := h; have := a.isLt; omega⟩
    have ho : o.val = 0 := rfl
    rw [sum_split _ o ho]
    have e (i : Fin n) : (if i.val = 0 then 0 else qvar (r,i,i)) =
        (if i.val = 0 then 0 else X (r,i,i)) := by
      by_cases hi : i.val = 0 <;> simp [qvar,hi]
    simp only [e]
    simp only [qvar,ho,and_self,↓reduceIte,neg_add_cancel]
  have : IsEmpty (Fin n) := not_nonempty_iff.mp h
  simp

theorem fill_E (r : ℕ) (a b : Fin n) : fill (lin r (E hn a b)) = qvar (r,a,b) := by
  rw [lin_eq,fill]
  simp only [map_sum,map_smul,aeval_X]
  simp only [evalE,Matrix.sub_apply,Matrix.smul_apply,sub_smul,Finset.sum_sub_distrib]
  have e (i j : Fin n) : ((if a = b then (n:ℂ)⁻¹ else 0) • (1:mat n) i j) • qvar (r,i,j) =
      if i = j then (if a = b then (n:ℂ)⁻¹ else 0) • qvar (r,i,i) else 0 := by
    by_cases h : i = j
    · subst j; simp
    simp [h]
  simp only [e,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,← Finset.smul_sum,fill_diag,smul_zero,sub_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Critical83.e]
    · intro j _ hj; simp [Critical83.e,Ne.symm hj]
    simp
  · intro j _ hj; simp [Critical83.e,Ne.symm hj]
  simp

theorem fp (p : R n) : fill (project hn p) = fill p := by
  have e : fill.comp (project hn) = fill := by
    apply MvPolynomial.algHom_ext
    rintro ⟨r,a,b⟩
    rw [AlgHom.comp_apply,project_X,fill_E]
    exact (aeval_X qvar _).symm
  exact DFunLike.congr_fun e p

theorem fr (p : R n) : fill (reset p) = reset p := by
  have e : fill.comp (reset (n := n)) = reset := by
    apply MvPolynomial.algHom_ext
    rintro ⟨r,a,b⟩
    rw [AlgHom.comp_apply,reset,aeval_X,flatVar]
    split
    · rw [map_zero]
    rw [fill,aeval_X,qvar,ite_eq_right (by assumption)]
  exact DFunLike.congr_fun e p

theorem reset_q (z : Idx n) : reset (qvar z) = qvar z := by
  rw [qvar]
  split
  · rw [map_neg,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : i.val = 0 <;> simp [reset,flatVar,e]
  rw [reset,aeval_X,flatVar,ite_eq_right (by assumption)]

theorem rf (p : R n) : reset (fill p) = fill p := by
  have e : reset.comp (fill (n := n)) = fill := by
    apply MvPolynomial.algHom_ext
    intro z
    rw [AlgHom.comp_apply,fill,aeval_X,reset_q]
  exact DFunLike.congr_fun e p

set_option maxHeartbeats 1800000 in
theorem reset_gen (p : Params n) : reset (gens p) = gens p := by
  have h : reset.comp (gens (n := n)) = gens := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,k⟩
    rw [AlgHom.comp_apply,gens,aeval_X,minorVars,minorGen,map_smul]
    have e : (matQ n).map (PowerSeries.map reset.toRingHom) = matQ n := by
      apply Matrix.ext
      intro a b
      apply PowerSeries.ext
      intro j
      rw [Matrix.map_apply,PowerSeries.coeff_map]
      simp only [matQ,Matrix.of_apply,PowerSeries.coeff_mk]
      exact reset_q _
    have he := mapEq reset.toRingHom (matQ n) (i.val+2) k
    dsimp only at he
    rw [e] at he
    exact congrArg (fun t => (signed (opposite (size_bound i)))⁻¹ • t) he
  exact DFunLike.congr_fun h p

theorem reset_mono (m : Idx n →₀ ℕ) : reset (mono m) = mono m ∨ reset (mono m) = 0 := by
  rw [reset,mono,aeval_monomial,map_one,one_mul,Finsupp.prod]
  by_cases h : ∀ i ∈ m.support, flatVar i = X i
  · left
    rw [← prod_X_pow_eq_monomial]
    exact Finset.prod_congr rfl fun i hi => by rw [h i hi]
  right
  obtain ⟨i,hi,ne⟩ := not_forall₂.mp h
  have z : flatVar i = 0 := by rw [flatVar] at ne ⊢; split <;> simp_all
  exact Finset.prod_eq_zero hi (by simp [z,Finsupp.mem_support_iff.mp hi])

end ArcSeq
end

noncomputable section
namespace ArcSeq
open MvPolynomial Fock
variable {n : ℕ} (hn : 2 ≤ n)

theorem project_hom (m : Idx n →₀ ℕ) :
    ∃ d, (project hn (mono m)).IsHomogeneous d := by
  rw [mono,← prod_X_pow_eq_monomial,map_prod]
  refine ⟨_,IsHomogeneous.prod _ _ (fun i => 1 * m i) ?_⟩
  rintro ⟨r,a,b⟩ _
  rw [map_pow,project_X]
  exact (lin_homogeneous _ _).pow _

abbrev Keep {ι : Type} (b : ι → R n) := {i : ι // reset (b i) = b i}
def retained {ι : Type} (b : ι → R n) (i : Keep b) : R n := project hn (b i.val)

variable {ι : Type} (b : ι → R n)
variable (hsel : ∀ i, reset (b i) = b i ∨ reset (b i) = 0)

theorem fill_gen (p : Params n) : fill (gens p) = gens p := by
  exact (congrArg fill (reset_gen p).symm).trans ((fr _).trans (reset_gen p))

theorem compare (u : Keep b →₀ Params n) :
    fill (gradedFamily (minors hn) (retained hn b) u) =
      gradedFamily gens b (Finsupp.mapDomain Subtype.val u) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,Finsupp.mapDomain_zero,map_zero]
  | add x y a c => rw [map_add,map_add,Finsupp.mapDomain_add,map_add,a,c]
  | single i p =>
    rw [graded_single,Finsupp.mapDomain_single,graded_single,map_mul,minors,AlgHom.comp_apply,fp,
      fill_gen,retained,fp]
    rw [show fill (b i.val) = b i.val from
      (congrArg fill i.property.symm).trans ((fr _).trans i.property)]

include hsel in
theorem generate_keep (u : ι →₀ Params n) :
    ∃ q, gradedFamily (minors hn) (retained hn b) q =
      project hn (reset (gradedFamily gens b u)) := by
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add x y a c =>
    obtain ⟨p,e⟩ := a
    obtain ⟨q,f⟩ := c
    exact ⟨p+q,by rw [map_add,map_add,map_add,map_add,e,f]⟩
  | single i p =>
    rw [graded_single,map_mul,reset_gen]
    rcases hsel i with h|h
    · exact ⟨Finsupp.single (⟨i,h⟩ : Keep b) p,by rw [graded_single,h,map_mul]; rfl⟩
    exact ⟨0,by rw [map_zero,h,mul_zero,map_zero]⟩

theorem minor_basis : homogeneousBasis hn (minors hn) := by
  obtain ⟨ι,a,hi,hs⟩ := gl_basis n
  let b : ι → R n := mono ∘ a
  have select (i) : reset (b i) = b i ∨ reset (b i) = 0 := reset_mono _
  have gen (p) : ∃ q, gradedFamily (minors hn) (retained hn b) q = project hn p := by
    obtain ⟨u,hu⟩ := hs (fill p)
    obtain ⟨q,hq⟩ := generate_keep hn b select u
    change gradedFamily gens b u = _ at hu
    exact ⟨q,by rw [hq,hu,rf,pf]⟩
  have non : Nonempty (Keep b) := by
    by_contra h
    obtain ⟨u,he⟩ := gen 1
    have e : u = 0 := Finsupp.ext fun i => (h ⟨i⟩).elim
    rw [e,map_zero,map_one] at he
    exact zero_ne_one he
  obtain ⟨i⟩ := non
  choose d hd using fun j : Keep b => project_hom hn (a j.val)
  refine ⟨Keep b,i,retained hn b,d,fun j => ⟨hd j,project_twice _ _⟩,?_,gen⟩
  intro u v e
  have eq := congrArg fill e
  rw [compare,compare] at eq
  exact Finsupp.mapDomain_injective Subtype.val_injective (hi eq)

variable {θ ψ : Params n →ₐ[ℂ] R n}

theorem subrange (h : ∀ p, ∃ q, ψ q = θ p) :
    ∃ f : Params n →ₐ[ℂ] Params n, ψ.comp f = θ := by
  choose g hg using fun j : Labels n => h (X j)
  refine ⟨aeval g,?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X,hg]

theorem swap_coefficients (f : Params n →ₐ[ℂ] Params n) (h : ψ.comp f = θ)
    (u : ι →₀ Params n) :
    gradedFamily θ b u = gradedFamily ψ b (Finsupp.mapRange f (map_zero f) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y a c => rw [map_add,Finsupp.mapRange_add (map_add f),map_add,a,c]
  | single i p => rw [graded_single,Finsupp.mapRange_single,graded_single,← h,AlgHom.comp_apply]

theorem basis_congr (hψ : homogeneousBasis hn ψ) (hθ : Function.Injective θ)
    (a : ∀ p, ∃ q, ψ q = θ p) (c : ∀ p, ∃ q, θ q = ψ p) : homogeneousBasis hn θ := by
  obtain ⟨ι,i,b,d,hb,hi,hs⟩ := hψ
  obtain ⟨f,hf⟩ := subrange a
  obtain ⟨g,hg⟩ := subrange c
  have inj : Function.Injective f := by
    intro x y e
    apply hθ
    rw [← hf,AlgHom.comp_apply,AlgHom.comp_apply,e]
  refine ⟨ι,i,b,d,hb,?_,?_⟩
  · intro u v e
    rw [swap_coefficients b f hf,swap_coefficients b f hf] at e
    exact Finsupp.ext (fun j => inj (DFunLike.congr_fun (hi e) j))
  intro p
  obtain ⟨u,hu⟩ := hs p
  exact ⟨_,(swap_coefficients b g hg u).symm.trans hu⟩

def minor_fixed (hn : 2 ≤ n) : Prop :=
  ∀ p, constantTrace hn (minors hn p)

def minor_slice (hn : 2 ≤ n) : Prop :=
  Function.Surjective (restrict.comp (minors hn))

theorem arc_basis (hf : minor_fixed hn) (hs : minor_slice hn) (hθ : coords hn θ) :
    homogeneousBasis hn θ := by
  apply basis_congr hn (minor_basis hn) hθ.1
  · intro p
    have hp := (hθ.2 _).mpr ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := hs (restrict (θ p))
    refine ⟨q,sub_eq_zero.mp (detect hn ?_ ?_ ?_)⟩
    · intro i x; rw [map_sub,(hf q).1,hp.1,sub_self]
    · intro i; rw [map_sub,(hf q).2,hp.2,sub_self]
    rw [map_sub,← AlgHom.comp_apply,hq,sub_self]
  exact fun p => (hθ.2 _).mp (hf p)

end ArcSeq
end

noncomputable section
namespace ArcSeq
open MvPolynomial Fock Critical83
variable {n : ℕ} (hn : 2 ≤ n)

def universal : MatS n := (matQ n).map (PowerSeries.map (project hn).toRingHom)

theorem universal_coeff (a b : Fin n) (k : ℕ) :
    PowerSeries.coeff k (universal hn a b) = lin k (E hn a b) := by
  rw [universal,Matrix.map_apply,PowerSeries.coeff_map]
  simp only [matQ,Matrix.of_apply,PowerSeries.coeff_mk]
  exact project_q hn (k,a,b)

theorem projected_minors (i : Fin (n-1)) (k : ℕ) :
    minors hn (X (i,k)) = (signed (opposite (size_bound i)))⁻¹ •
      PowerSeries.coeff k (minSum (universal hn) (i.val+2)) := by
  rw [minors,AlgHom.comp_apply,gens,aeval_X,minorVars,minorGen,map_smul]
  exact congrArg (fun t : R n => (signed (opposite (size_bound i)))⁻¹ • t)
    (mapEq (project hn).toRingHom (matQ n) (i.val+2) k)

def infinitesimal (r : ℕ) (x : lieN n) : MatS n :=
  Matrix.of fun a b => PowerSeries.X ^ r * PowerSeries.C (algebraMap ℂ (R n) (x.val b a))

theorem infinitesimal_left (r k : ℕ) (x : lieN n) (a b c d : Fin n) :
    PowerSeries.coeff k (infinitesimal r x a b * universal hn c d) =
      if r ≤ k then x.val b a • lin (k-r) (E hn c d) else 0 := by
  rw [infinitesimal,Matrix.of_apply,mul_assoc,PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C_mul,universal_coeff,Algebra.smul_def]

theorem infinitesimal_right (r k : ℕ) (x : lieN n) (a b c d : Fin n) :
    PowerSeries.coeff k (universal hn c d * infinitesimal r x a b) =
      if r ≤ k then x.val b a • lin (k-r) (E hn c d) else 0 := by
  rw [mul_comm,infinitesimal_left]

theorem universal_adj (r : ℕ) (x : lieN n) (a b : Fin n) :
    diff (adj hn r x) (universal hn a b) =
      (infinitesimal r x * universal hn - universal hn * infinitesimal r x) a b := by
  apply PowerSeries.ext
  intro k
  rw [diff_coeff,universal_coeff,adj_lin,actE,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.mul_apply,map_sub,map_sum,map_sum]
  by_cases h : r ≤ k <;>
    simp only [infinitesimal_left,infinitesimal_right,h,↓reduceIte,map_sub,map_sum,map_smul,
      Finset.sum_const_zero,sub_zero]

theorem universal_center (r : ℕ) (a b : Fin n) :
    diff (centerD r) (universal hn a b) =
      ((0 : MatS n) * universal hn - universal hn * 0) a b := by
  rw [zero_mul,mul_zero,sub_zero,Matrix.zero_apply]
  apply PowerSeries.ext
  intro k
  rw [diff_coeff,universal_coeff,center_lin,map_zero]

theorem fixed_polynomial (δ : Derivation ℂ (R n) (R n)) (H : MatS n)
    (he : ∀ a b, diff δ (universal hn a b) = (H * universal hn - universal hn * H) a b)
    (p : Params n) : δ (minors hn p) = 0 := by
  have h (z : Labels n) : δ (minors hn (X z)) = 0 := by
    obtain ⟨i,k⟩ := z
    have e := congrArg (PowerSeries.coeff k)
      (fixed_minSum (diff δ) (diff_one δ) (diff_mul δ) (universal hn) H he (size_bound i))
    rw [diff_coeff,map_zero] at e
    rw [projected_minors,Derivation.map_smul,e,smul_zero]
  induction p using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,MvPolynomial.algebraMap_eq,derivation_C]
  | add p q a b => rw [map_add,map_add,a,b,add_zero]
  | mul_X p i a => rw [map_mul,Derivation.leibniz,h,a,smul_zero,smul_zero,add_zero]

theorem proved_fixed : minor_fixed hn := by
  intro p
  exact ⟨fun r x => fixed_polynomial hn _ _ (universal_adj hn r x) p,
    fun r => fixed_polynomial hn _ _ (universal_center hn r) p⟩

end ArcSeq
end

/- The unique surviving determinant term on the companion slice. -/

noncomputable section
namespace ArcSeq
open Finset Fock MvPolynomial
variable {n d : ℕ} {s : Finset (Fin n)}

def corner (h : d ≤ n) (hd : 0 < d) : first n d :=
  ⟨⟨d-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩⟩

def succRow (h : d ≤ n) (i : first n d) : first n d :=
  have hi : i.val.val < d := (mem_filter.mp i.property).2
  let j := if i.val.val = d-1 then 0 else i.val.val+1
  have hj : j < d := by dsimp [j]; split <;> omega
  ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem succRow_eq (h : d ≤ n) (i : first n d) :
    (succRow h i).val.val = if i.val.val = d-1 then 0 else i.val.val+1 := rfl

theorem succ_inj (h : d ≤ n) : Function.Injective (succRow h) := by
  intro i j e
  have he := congrArg (fun z : first n d => z.val.val) e
  rw [succRow_eq,succRow_eq] at he
  exact Subtype.ext (Fin.ext (by split_ifs at he <;> omega))

def rot (h : d ≤ n) : Equiv.Perm (first n d) :=
  Equiv.ofBijective (succRow h) (Finite.injective_iff_bijective.mp (succ_inj h))

theorem rot_eq (h : d ≤ n) (i : first n d) :
    (rot h i).val.val = if i.val.val = d-1 then 0 else i.val.val+1 := rfl

def follows (π : Equiv.Perm s) : Prop := ∀ i : s, (π i).val.val = 0 ∨ (π i).val.val = i.val.val+1

theorem pred_mem (π : Equiv.Perm s) (h : follows π) (j : Fin n) (hj : j ∈ s) (k : ℕ)
    (hk : k ≤ j.val) : ∃ i ∈ s, i.val = k := by
  induction j using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
  | h j ih =>
    rcases hk.eq_or_lt with rfl|hlt
    · exact ⟨j,hj,rfl⟩
    obtain ⟨i,he⟩ := π.surjective ⟨j,hj⟩
    have e := h i
    rw [he] at e
    dsimp at e
    exact ih i.val (show i.val.val < j.val by omega) i.property (by omega)

theorem follows_first (π : Equiv.Perm s) (h : follows π) (hs : s.card = d) (hd : d ≤ n) :
    s = first n d := by
  apply eq_of_subset_of_card_le _ ((first_card hd).trans hs.symm).le
  intro a ha
  have t : first n (a.val+1) ⊆ s := by
    intro j hj
    have u := (mem_filter.mp hj).2
    obtain ⟨i,hi,e⟩ := pred_mem π h a ha j.val (by omega)
    rwa [← Fin.ext e]
  have z := card_le_card t
  rw [first_card (by omega),hs] at z
  exact mem_filter.mpr ⟨mem_univ _,z⟩

theorem follows_unique (h : d ≤ n) (π : Equiv.Perm (first n d)) (hp : follows π) :
    π = rot h := by
  apply Equiv.ext
  intro i
  have hi : i.val.val < d := (mem_filter.mp i.property).2
  let j := corner h (show 0 < d by omega)
  have hj : j.val.val = d-1 := rfl
  have e : (π j).val.val = 0 := by
    have ht : (π j).val.val < d := (mem_filter.mp (π j).property).2
    have := hp j
    omega
  apply Subtype.ext
  apply Fin.ext
  rw [rot_eq]
  split
  · rename_i he
    rw [show i = j from Subtype.ext (Fin.ext (by omega)),e]
  rename_i he
  rcases hp i with z|z
  · have ht : i = j := π.injective (Subtype.ext (Fin.ext (z.trans e.symm)))
    exact (he (by rw [ht,hj])).elim
  exact z

def sliceMat (n : ℕ) := Matrix.of fun a b : Fin n =>
  PowerSeries.mk fun r => entry (r,a,b)

def sliceTerm (s : Finset (Fin n)) (π : Equiv.Perm s) :=
  ∏ i, sliceMat n (π i).val i.val

theorem slice_zero {π : Equiv.Perm s} (ne : ¬ follows π) : sliceTerm s π = 0 := by
  unfold follows at ne
  obtain ⟨i,h⟩ := not_forall.mp ne
  apply prod_eq_zero (mem_univ i)
  apply PowerSeries.ext
  intro k
  simp [sliceMat,entry,jordan,not_or.mp h |>.1,not_or.mp h |>.2]

theorem slice_one (a b : Fin n) (he : a.val = b.val+1) : sliceMat n a b = 1 := by
  apply PowerSeries.ext
  intro k
  simp [sliceMat,entry,jordan,he,PowerSeries.coeff_one]

theorem slice_rot (h : d ≤ n) (hd : 0 < d) :
    sliceTerm (first n d) (rot h) =
      sliceMat n (rot h (corner h hd)).val (corner h hd).val := by
  unfold sliceTerm
  rw [prod_eq_single (corner h hd)]
  · intro i _ ne
    apply slice_one
    rw [rot_eq,ite_eq_right]
    intro e
    exact ne (Subtype.ext (Fin.ext e))
  simp

theorem minor_slice_else (h : d ≤ n) (hs : s.card = d) (ne : s ≠ first n d) :
    ((sliceMat n).submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det = 0 := by
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro π _
  change Equiv.Perm.sign π • sliceTerm s π = 0
  rw [slice_zero (fun t => ne (follows_first π t hs h)),smul_zero]

theorem slice_det (h : d ≤ n) (hd : 0 < d) :
    (∑ s ∈ univ.powersetCard d, ((sliceMat n).submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det) =
    Equiv.Perm.sign (rot h) • sliceMat n (rot h (corner h hd)).val (corner h hd).val := by
  rw [sum_eq_single_of_mem (first n d) (mem_powersetCard.mpr ⟨subset_univ _,first_card h⟩)]
  · rw [Matrix.det_apply,sum_eq_single_of_mem (rot h) (mem_univ _)]
    · exact congrArg (fun p => Equiv.Perm.sign (rot h) • p) (slice_rot h hd)
    intro π _ ne
    change Equiv.Perm.sign π • sliceTerm _ π = 0
    rw [slice_zero (fun t => ne (follows_unique h π t)),smul_zero]
  intro s hs ne
  exact minor_slice_else h (mem_powersetCard.mp hs).2 ne

end ArcSeq
end

noncomputable section
namespace ArcSeq
open MvPolynomial Fock
variable {n : ℕ} (hn : 2 ≤ n)

theorem slice_matrix :
    (matQ n).map (PowerSeries.map (restrict.comp (project hn)).toRingHom) = sliceMat n := by
  apply Matrix.ext
  intro a b
  apply PowerSeries.ext
  intro k
  rw [Matrix.map_apply,PowerSeries.coeff_map]
  simp only [matQ,sliceMat,Matrix.of_apply,PowerSeries.coeff_mk]
  change restrict (project hn (qvar (k,a,b))) = entry (k,a,b)
  rw [project_q,restricted_E]

theorem slice_edge (i : Fin (n-1)) (k : ℕ) (hd : 0 < i.val+2) :
    PowerSeries.coeff k (sliceMat n (rot (size_bound i) (corner (size_bound i) hd)).val
      (corner (size_bound i) hd).val) = X (i,k) := by
  simp only [sliceMat,Matrix.of_apply,PowerSeries.coeff_mk,entry]
  have e : (corner (size_bound i) hd).val.val = i.val+2-1 := rfl
  have he : (rot (size_bound i) (corner (size_bound i) hd)).val.val = 0 ∧
      (corner (size_bound i) hd).val.val ≠ 0 := ⟨by rw [rot_eq,ite_eq_left e], by omega⟩
  rw [dite_eq_left he]
  congr 2

def factor (i : Fin (n-1)) := (signed (opposite (size_bound i)))⁻¹ * signed (rot (size_bound i))

theorem factor_ne (i : Fin (n-1)) : factor i ≠ 0 :=
  mul_ne_zero (inv_ne_zero (signed_ne _)) (signed_ne _)

set_option maxHeartbeats 1800000 in
theorem slice_var (i : Fin (n-1)) (k : ℕ) :
    (restrict.comp (minors hn)) (X (i,k)) = factor i • X (i,k) := by
  let f := restrict.comp (project hn)
  have e := mapEq f.toRingHom (matQ n) (i.val+2) k
  dsimp only at e
  have hd : 0 < i.val+2 := by omega
  rw [slice_matrix hn,slice_det (size_bound i) hd,Units.smul_def,map_zsmul,slice_edge] at e
  change f (gens (X (i,k))) = _
  rw [gens,aeval_X,minorVars,minorGen,map_smul,factor,mul_smul]
  apply congrArg (fun t : Params n => (signed (opposite (size_bound i)))⁻¹ • t)
  rw [signed,Int.cast_smul_eq_zsmul]
  exact e

theorem proved_slice : minor_slice hn := by
  let g : Params n →ₐ[ℂ] Params n := aeval fun z : Labels n => (factor z.1)⁻¹ • X z
  have e : (restrict.comp (minors hn)).comp g = AlgHom.id ℂ (Params n) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,k⟩
    unfold g
    rw [AlgHom.comp_apply,aeval_X,map_smul,slice_var,inv_smul_smul₀ (factor_ne i)]
    rfl
  exact fun p => ⟨g p,DFunLike.congr_fun e p⟩

end ArcSeq
end

/- The free basis for the invariant coordinates and the filtered conclusion. -/

theorem Fock.arcs : Fock.arcFree := by
  intro n hn θ hθ
  exact ArcSeq.arc_basis hn (ArcSeq.proved_fixed hn) (ArcSeq.proved_slice hn) hθ

theorem CriticalSymbols.completed : CriticalSymbols.remaining :=
  Fock.of_arcs Fock.arcs

theorem Conjectures.Langlands.FeiginFrenkelCriticalCenterAndOperIsomorphism : (∀ (n : ℕ) (hn2 : 2 ≤ n),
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
let Zset : Set V := { v : V | ∀ (r : ℕ) (x : g), mode (r : ℤ) x • v = 0 }
let weightSub : ℕ → Submodule ℂ V := fun d =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ (l.map Prod.fst).sum = d ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let pbwFil : ℕ → Submodule ℂ V := fun m =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ l.length ≤ m ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let E0 : Fin n → Fin n → g := fun a b =>
  ⟨Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ)),
   by
     change Matrix.trace (Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ))) = 0
     simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
     by_cases h : a = b
     · subst h
       have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
       simp [Matrix.trace_single_eq_same, inv_mul_cancel₀ hn]
     · simp [h]⟩
let chevalley : ℕ → V := fun d =>
  Finset.sum Finset.univ (fun α : Fin d → Fin n =>
    (List.ofFn (fun j : Fin d => E0 (α j) (α ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (le_refl _))⟩))).foldr
      (fun x acc => mode (-1) x • acc) vac)
∃ (Z : Subalgebra ℂ (Module.End U V)) (T : Module.End ℂ V) (S : Fin (n - 1) → Z),
  (∀ f : Module.End U V, f ∈ Z ↔ f vac ∈ Zset) ∧
  (∀ f g₁ : Z, f * g₁ = g₁ * f) ∧
  (T vac = 0 ∧ ∀ (r : ℤ) (x : g) (v : V), T (mode r x • v) = (-(r : ℂ)) • (mode (r - 1) x • v) + mode r x • (T v)) ∧
  (∀ f : Z, ∃ Tf : Z, Tf.1 vac = T (f.1 vac)) ∧
  (∀ i : Fin (n - 1), (S i).1 vac ∈ weightSub (i.1 + 2) ∧ (S i).1 vac ∈ pbwFil (i.1 + 2)) ∧
  (∃ (Φ : MvPolynomial (Fin (n - 1) × ℕ) ℂ ≃ₐ[ℂ] Z),
    ∀ (i : Fin (n - 1)) (k : ℕ), (Φ (MvPolynomial.X (i, k))).1 vac = (T ^ k) ((S i).1 vac)) ∧
  (∀ i : Fin (n - 1), ∃ c : ℂ, c ≠ 0 ∧ (S i).1 vac - c • chevalley (i.1 + 2) ∈ pbwFil (i.1 + 1)) ∧
  (∃ (cZ : CommRing Z) (mZV : @Module Z V cZ.toSemiring _),
    (∀ (z : Z) (v : V), @HSMul.hSMul Z V V (@instHSMul Z V mZV.toSMul) z v = z.1 v) ∧
    @Module.Flat Z V cZ.toCommSemiring _ mZV)) := by
  exact CriticalSymbols.from_graded CriticalSymbols.completed
