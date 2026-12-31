import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Prod
import Conjectures.Goldbach.SharpAvoidedMultipleWeights.PartB

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

variable {ι G : Type} [AddCommGroup G] {h k x y a b : ℤ} {d : ℕ}
variable {s : Finset ι} {p : ι → ℤ × G}

def amplify (k : ℤ) (p : ι → ℤ × G) (i : ι) := (k*(p i).1,(p i).2)

theorem amplify_zero (s : Finset ι) (p : ι → ℤ × G) (hk : 0 < k) :
    (∑ i ∈ s, amplify k p i) = 0 ↔ (∑ i ∈ s, p i) = 0 := by
  change (∑ i ∈ s, (k*(p i).1,(p i).2)) = 0 ↔ (∑ i ∈ s, ((p i).1,(p i).2)) = 0
  rw [pair_zero,pair_zero,← mul_sum,mul_eq_zero,or_iff_right hk.ne']

theorem Atom.amplify (v : Atom p s) (hk : 0 < k) : Atom (QuotaMoves.amplify k p) s :=
  ⟨v.nonempty,(amplify_zero _ _ hk).mpr v.zero,
    fun t sub ne z => v.least t sub ne ((amplify_zero _ _ hk).mp z)⟩

theorem realize_stride_aux (hd : 0 < d) (hk : 0 < k) (lt : k < h)
    (bez : a*h+b*(h-k) = 1) :
    Realizes (Stride (ZMod d) h k k) (d*pitch h k) := by
  have hm : 1 ≤ h := by omega
  have hn : 1 ≤ h-k := by omega
  let S := series d h (h-k)
  let p := tagged_sign d h (h-k) a b
  let f := fun _ : ℤ => (1:ℤ)
  let g : ℤ ⊕ ℕ → ℤ := Sum.elim (signs 0 (h-k)) (fun _ => h)
  let R := Finset.range S.card
  have atom : Atom p S := signed_atom hd hm hn bez
  have count : (∑ i ∈ S, f i) = (R.card : ℤ) := by simp [f,R]
  refine ⟨ℤ ⊕ ℕ,S.disjSum R,amplify k (bridge p f),g,(atom.boost count).amplify hk,?_,?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · change Stride (ZMod d) h k k (k*1,p j) (signs 0 (h-k) j)
      simp only [Stride,Budget,increase,neutral,p,tagged_sign,Prod.fst_neg,Prod.snd_neg,
        signs,mul_one,abs_of_pos hk,dvd_refl,and_true]
      split_ifs <;> omega
    · change Stride (ZMod d) h k k (k*(-1),0) h
      simp only [Stride,Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,
        mul_neg,mul_one,abs_neg,abs_of_pos hk,dvd_neg,dvd_refl,and_true]
      omega
  · have card : (S.card : ℤ) = (d : ℤ)*(h+(h-k)) := by
      have e := series_sum hd hm hn 1 1
      have l : signs 1 1 = fun _ => 1 := by funext i; simp [signs]
      rw [l,sum_const,nsmul_eq_mul,mul_one,mul_one,mul_one] at e
      exact e
    rw [sum_disjSum]
    change (∑ i ∈ series d h (h-k), signs 0 (h-k) i) + (∑ _i ∈ range S.card, h) = _
    rw [series_sum hd hm hn,sum_const,nsmul_eq_mul,card_range,card,pitch]
    ring

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

variable {G : Type} [AddCommGroup G] {h k r z : ℤ} {d : ℕ}

theorem realize_constant (a : Attained G d) (hh : 1 ≤ h) (hk : 0 ≤ k) (r : ℤ) :
    Realizes (Stride G h k r) (d*(h*h)) := by
  obtain ⟨ι,s,p,g,atom,fit,val⟩ := realize_one a hh
  refine ⟨ι,s,fun i => ((0 : ℤ),p i),g,⟨atom.nonempty,?_,?_⟩,?_,val⟩
  · rw [pair_zero,sum_const_zero]
    exact ⟨rfl,atom.zero⟩
  · intro t sub ne e
    exact atom.least t sub ne ((pair_zero _ _ _).mp e).2
  · intro i hi
    refine ⟨?_,by simpa only [abs_zero] using hk,dvd_zero _⟩
    simpa only [Budget,increase,Prod.fst_neg,Prod.snd_neg,neg_zero,max_self,zero_add] using fit i hi

theorem full_pitch (cap : Cap G d) (a : Attained G d) (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Stride G h h h) z ↔ d*(h*h) ≤ z+1 := by
  have b := pitch_limit cap (show 0 < h by omega) le_rfl
  simp only [pitch,sub_self,mul_zero,add_zero] at b
  exact threshold hz b (realize_constant a hh (by omega) _)

theorem coprime_pitch (d : ℕ) [NeZero d] (hk : 0 < k) (u : k ≤ h)
    (cop : IsCoprime h k) (hz : 0 ≤ z) :
    Fills (Stride (ZMod d) h k k) z ↔ d*pitch h k ≤ z+1 := by
  rcases u.eq_or_lt with e|lt
  · subst k
    simpa only [pitch,sub_self,mul_zero,add_zero] using
      full_pitch (cyclic_cap d) (cyclic_attained d) (show 1 ≤ h by omega) hz
  obtain ⟨x,y,bez⟩ := cop
  have e : (x+y)*h+(-y)*(h-k) = 1 := by
    calc
      _ = x*h+y*k := by ring
      _ = _ := bez
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  exact threshold hz (pitch_limit (cyclic_cap d) hk u) (realize_stride_aux hd hk lt e)

theorem unit_stride (d : ℕ) [NeZero d] (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Stride (ZMod d) h 1 1) z ↔ d*(3*h*h-3*h+1) ≤ z+1 := by
  rw [coprime_pitch d (by decide : (0:ℤ) < 1) hh
    (show IsCoprime h 1 from ⟨0,1,by ring⟩) hz]
  rw [show pitch h 1 = 3*h*h-3*h+1 by unfold pitch; ring]

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

variable {ι G : Type} [AddCommGroup G] {h m k r : ℤ} {d : ℕ} {s : Finset ι}
variable {q : ι → G}

def invert (r : ℤ) (p : ι → ℤ × ℤ × G) (i : ι) := (-(r*(p i).2.1),-(p i).1,(p i).2.2)

theorem invert_zero (s : Finset ι) (p : ι → ℤ × ℤ × G) (hr : 0 < r) :
    (∑ i ∈ s, invert r p i) = 0 ↔ (∑ i ∈ s, p i) = 0 := by
  let x := fun i => (p i).1
  let y := fun i => (p i).2.1
  let q := fun i => (p i).2.2
  change (∑ i ∈ s, (-(r*y i),-x i,q i)) = 0 ↔ (∑ i ∈ s, (x i,y i,q i)) = 0
  simp only [pair_zero,sum_neg_distrib,neg_eq_zero,← mul_sum,mul_eq_zero,or_iff_right hr.ne',
    and_left_comm]

theorem Atom.invert {p : ι → ℤ × ℤ × G} (v : Atom p s) (hr : 0 < r) :
    Atom (QuotaMoves.invert r p) s :=
  ⟨v.nonempty,(invert_zero _ _ hr).mpr v.zero,
    fun t sub ne e => v.least t sub ne ((invert_zero _ _ hr).mp e)⟩

theorem realize_stair (hit : Attained G d) (hr : 0 < r) (hm : 1 ≤ m)
    (e : r*m = k) (u : k ≤ h) :
    Realizes (Stride G h k r) (d*(m*(h*h)+(h-k))) := by
  obtain ⟨ι,s,q,a,c⟩ := hit
  have rm : r ≤ k := e ▸ le_mul_of_one_le_right hr.le hm
  have hp : 0 < h := by omega
  let X := range ((s.card : ℤ)*m).toNat
  have xc : (X.card : ℤ) = (s.card : ℤ)*m := by
    unfold X
    rw [card_range,Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))]
  let Y := range ((X.card : ℤ)*h).toNat
  have yc : (Y.card : ℤ) = (X.card : ℤ)*h := by
    unfold Y
    rw [card_range,Int.toNat_of_nonneg (mul_nonneg (by omega) hp.le)]
  let x := fun _ : ι => m
  let y : ι ⊕ ℕ → ℤ := Sum.elim (fun _ => 0) (fun _ => h)
  let p := bridge (bridge q x) y
  let g : (ι ⊕ ℕ) ⊕ ℕ → ℤ :=
    Sum.elim (Sum.elim (fun _ => h) (fun _ => h-r)) (fun _ => h-1)
  have ax : (∑ i ∈ s, x i) = X.card := by rw [xc]; simp [x]
  have ay : (∑ i ∈ s.disjSum X, y i) = Y.card := by
    rw [yc,sum_disjSum]
    change (∑ _i ∈ s, (0:ℤ)) + (∑ _i ∈ X, h) = _
    simp
  refine ⟨(ι ⊕ ℕ) ⊕ ℕ,(s.disjSum X).disjSum Y,invert r p,g,
    ((a.boost ax).boost ay).invert hr,?_,?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩|⟨j,_,rfl⟩
    · rcases mem_disjSum.mp hj with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
      · change Stride G h k r (-(r*m),-0,q i) h
        refine ⟨?_,?_,dvd_neg.mpr (dvd_mul_right _ _)⟩
        · simp only [Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,e]; omega
        · rw [e,abs_neg,abs_of_pos (show 0 < k by omega)]
      · change Stride G h k r (-(r*(-1)),-h,0) (h-r)
        refine ⟨?_,?_,dvd_neg.mpr (dvd_mul_right _ _)⟩
        · simp only [Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,mul_neg,mul_one]; omega
        · rw [mul_neg,mul_one,neg_neg,abs_of_pos hr]; exact rm
    · change Stride G h k r (-(r*0),-(-1),0) (h-1)
      rw [mul_zero,neg_zero,neg_neg]
      refine ⟨?_,by rw [abs_zero]; omega,dvd_zero _⟩
      simp only [Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg]
      omega
  · rw [sum_disjSum,sum_disjSum]
    change (∑ _i ∈ s, h) + (∑ _i ∈ X, (h-r)) + (∑ _i ∈ Y, (h-1)) = _
    simp only [sum_const,nsmul_eq_mul,yc,xc,c]
    rw [← e]
    ring

theorem stair_sharp (cap : Cap G d) (hit : Attained G d) (hr : 0 < r) (hm : 1 ≤ m)
    (e : r*m = h) {z : ℤ} (hz : 0 ≤ z) :
    Fills (Stride G h h r) z ↔ (d : ℤ)*(m*(h*h)) ≤ z+1 := by
  have rm : r ≤ h := e ▸ le_mul_of_one_le_right hr.le hm
  have b : slab h h ≤ r*(m*(h*h)) := by
    rw [slab,sub_self,mul_zero,sub_zero,← mul_assoc,e,mul_assoc]
  have v := realize_stair hit hr hm e le_rfl
  rw [sub_self,add_zero] at v
  exact threshold hz (stride_limit cap hr rm le_rfl b) v

theorem constant_sharp (cap : Cap G d) (hit : Attained G d) (hh : 1 ≤ h)
    (r : ℤ) {z : ℤ} (hz : 0 ≤ z) :
    Fills (Stride G h 0 r) z ↔ (d : ℤ)*(h*h) ≤ z+1 := by
  refine threshold hz ?_ (realize_constant hit hh le_rfl r)
  intro ι s p g a legal
  have zero : ∀ t ⊆ s, (∑ i ∈ t, p i) = 0 ↔ (∑ i ∈ t, (p i).2) = 0 := by
    intro t sub
    have x : (∑ i ∈ t, (p i).1) = 0 :=
      sum_eq_zero fun i hi => abs_nonpos_iff.mp (legal _ (sub hi)).2.1
    change (∑ i ∈ t, ((p i).1,(p i).2)) = 0 ↔ _
    rw [pair_zero,x,and_iff_right rfl]
  refine limit_one cap hh ι s (fun i => (p i).2) g
    ⟨a.nonempty,(zero _ Subset.rfl).mp a.zero,
      fun t sub ne e => a.least t sub ne ((zero _ sub).mpr e)⟩ ?_
  intro i hi
  have l := (legal i hi).1
  have x := abs_nonpos_iff.mp (legal i hi).2.1
  simpa only [Budget,increase,Prod.fst_neg,Prod.snd_neg,x,neg_zero,max_self,zero_add] using l

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι : Type*} {h q P n : ℤ}

structure Track (ι : Type*) (h q P : ℤ) where
  all : Finset ι
  paired : Finset ι
  len : ι → ℤ
  cost : ι → ℤ
  sub : paired ⊆ all
  ne : all.Nonempty
  single : ∀ i ∈ all, i ∉ paired → len i ≤ h
  limit : ∀ i ∈ paired, len i ≤ h+q
  nonneg : ∀ i ∈ all, 0 ≤ cost i
  total : (∑ i ∈ all, len i) = P

namespace Track

variable (A : Track ι h q P)

def count : ℤ := A.all.card
def linked : ℤ := A.paired.card
def loss : ℤ := ∑ i ∈ A.all, A.cost i

theorem positive : 0 < A.count := Nat.cast_pos.mpr (card_pos.mpr A.ne)
theorem weak : 0 ≤ A.linked := Nat.cast_nonneg _
theorem small : A.linked ≤ A.count := Int.ofNat_le.mpr (card_le_card A.sub)
theorem loss_nonneg : 0 ≤ A.loss := sum_nonneg A.nonneg

theorem mass_cap (cut : ∀ i ∈ A.paired, A.len i ≤ n) :
    P ≤ A.linked*n+(A.count-A.linked)*h := by
  have b := sum_sdiff (f := A.len) A.sub
  refine A.total.symm.le.trans ?_
  rw [← b,add_comm]
  apply add_le_add
  · exact (sum_le_sum cut).trans_eq (by simp [linked])
  · have f : ∀ i ∈ A.all \ A.paired, A.len i ≤ h :=
      fun i hi => A.single i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    exact (sum_le_sum f).trans_eq (by
      simp [count,linked,card_sdiff_of_subset A.sub,Nat.cast_sub (card_le_card A.sub)])

theorem loss_cap (cut : ∀ i ∈ A.paired, n ≤ A.cost i) : A.linked*n ≤ A.loss := by
  calc
    _ = ∑ _i ∈ A.paired, n := by simp [linked]
    _ ≤ ∑ i ∈ A.paired, A.cost i := sum_le_sum cut
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg A.sub fun i hi _ => A.nonneg i hi

theorem long (mass : A.count*n ≤ P) (big : h < n) : ∃ i ∈ A.paired, n ≤ A.len i := by
  by_contra bad
  push Not at bad
  have e : ∀ i ∈ A.all, A.len i ≤ n-1 := by
    intro i hi
    by_cases t : i ∈ A.paired
    · have := bad i t; omega
    · have := A.single i hi t; omega
  have a : P ≤ A.count*(n-1) := by
    refine A.total.symm.le.trans ?_
    exact (sum_le_sum e).trans_eq (by simp [count,mul_sub])
  nlinarith only [a,mass,A.positive]

theorem peak (mass : A.count*n ≤ P) (p : 0 < A.linked) (u : h-n < A.linked) :
    ∃ i ∈ A.paired, n-(A.count-A.linked) ≤ A.len i ∧
      (A.len i = n-(A.count-A.linked) → A.linked = A.count) ∧
      (A.linked = A.count → A.len i = n → ∀ j ∈ A.all, A.len j = n) := by
  obtain ⟨i,hi,hiMax⟩ := exists_max_image _ A.len
    (card_pos.mp (show 0 < A.paired.card by unfold linked at p; omega))
  have cap := A.mass_cap hiMax
  have part := A.small
  have slack := mul_nonneg (sub_nonneg.mpr part) (sub_nonneg.mpr u.le)
  have le : n-(A.count-A.linked) ≤ A.len i := by
    apply le_of_mul_le_mul_left _ p
    nlinarith only [mass,cap,slack]
  refine ⟨i,hi,le,?_,?_⟩
  · intro e
    by_contra d
    have z := mul_pos (sub_pos.mpr (lt_of_le_of_ne part d)) (sub_pos.mpr u)
    rw [e] at cap
    nlinarith only [mass,cap,z]
  intro eq f
  have full : A.paired = A.all :=
    eq_of_subset_of_card_le A.sub (by unfold linked count at eq; omega)
  have upper : ∀ j ∈ A.all, A.len j ≤ n := by
    intro j hj
    exact (hiMax j (full.symm ▸ hj)).trans_eq f
  intro j hj
  by_contra bad
  have t := sum_lt_sum upper ⟨j,hj,lt_of_le_of_ne (upper _ hj) bad⟩
  rw [A.total,sum_const,nsmul_eq_mul] at t
  exact t.not_ge mass

end Track

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι : Type*} {h q P : ℤ} {A B : Track ι h q P}

structure Apart (A B : Track ι h q P) : Prop where
  length : ∀ i ∈ A.paired, ∀ j ∈ B.paired, A.len i+B.len j ≤ h+q
  left : ∀ i ∈ A.paired, ∀ j ∈ B.paired, B.len j-h ≤ A.cost i
  right : ∀ i ∈ A.paired, ∀ j ∈ B.paired, A.len i-h ≤ B.cost j
  meet : ∀ i ∈ A.paired, ∀ j ∈ B.paired, A.len i+B.len j = h+q →
    A.len i < h → B.len j < h → 1 ≤ A.cost i+B.cost j

def earnings (A B : Track ι h q P) :=
  h*(A.count+B.count)+q*(A.linked+B.linked)-P-(A.loss+B.loss)

def reduced (h q : ℤ) := h*h+h*q+q*q-q

theorem earnings_swap (A B : Track ι h q P) : earnings A B = earnings B A := by
  unfold earnings; ring

theorem Apart.flip (e : Apart A B) : Apart B A where
  length := fun i hi j hj => by have := e.length j hj i hi; omega
  left := fun i hi j hj => e.right j hj i hi
  right := fun i hi j hj => e.left j hj i hi
  meet := fun i hi j hj d x y => by
    have := e.meet j hj i hi (by omega) y x
    omega

theorem Apart.long_side (e : Apart A B) (p : 0 < q) (mass : A.count*B.count ≤ P)
    (n : h < B.count) : earnings A B ≤ reduced h q := by
  obtain ⟨i,hi,l⟩ := A.long mass n
  have lim : B.count ≤ h+q := l.trans (A.limit _ hi)
  have t := B.mass_cap (n := h+q-B.count) fun j hj => by
    have := e.length _ hi j hj
    omega
  have u := B.loss_cap (n := B.count-h) fun j hj => by
    have := e.right _ hi j hj
    omega
  have bound : A.count+B.linked ≤ h+q := by
    apply le_of_mul_le_mul_left _ B.positive
    nlinarith only [mass,t,mul_le_mul_of_nonneg_left B.small p.le]
  have z := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr lim)
  have b := mul_le_mul_of_nonneg_left (show h+1 ≤ B.count by omega) p.le
  unfold earnings reduced
  nlinarith only [z,b,u,mass,A.loss_nonneg,mul_le_mul_of_nonneg_left A.small p.le]

theorem short_tracks (p : 0 < q) (mass : A.count*B.count ≤ P)
    (m : A.count ≤ h) (n : B.count ≤ h)
    (big : reduced h q < earnings A B) :
    h+q ≤ A.linked+B.linked := by
  have e := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr n)
  unfold earnings reduced at big
  have lower : h+q ≤ A.linked+B.linked := by
    by_contra! d
    have t := mul_le_mul_of_nonneg_left (show A.linked+B.linked+1 ≤ h+q by omega) p.le
    nlinarith only [big,e,t,mass,A.loss_nonneg,B.loss_nonneg]
  exact lower

theorem Apart.saturated (e : Apart A B) (p : 0 < q) (mass : A.count*B.count ≤ P)
    (big : reduced h q < earnings A B) :
    A.count ≤ h ∧ B.count ≤ h ∧ A.linked = A.count ∧ B.linked = B.count ∧
    A.count+B.count = h+q ∧ (∀ i ∈ A.all, A.len i = B.count) ∧
    (∀ j ∈ B.all, B.len j = A.count) ∧ A.loss+B.loss < q := by
  have m : A.count ≤ h := le_of_not_gt fun d =>
    big.not_ge ((earnings_swap A B).le.trans (e.flip.long_side p ((mul_comm ..).trans_le mass) d))
  have n : B.count ≤ h := le_of_not_gt fun d => big.not_ge (e.long_side p mass d)
  have lower := short_tracks p mass m n big
  have l := A.small
  have r := B.small
  obtain ⟨i,hi,u,eqI,allI⟩ := A.peak mass (by omega) (by omega)
  obtain ⟨j,hj,v,eqJ,allJ⟩ := B.peak ((mul_comm ..).trans_le mass) (by omega) (by omega)
  have rel := e.length i hi j hj
  have a := eqI (by omega)
  have b := eqJ (by omega)
  have count : A.count+B.count = h+q := by omega
  refine ⟨m,n,a,b,count,allI a (by omega),allJ b (by omega),?_⟩
  have slack := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr n)
  unfold earnings reduced at big
  rw [a,b,count] at big
  nlinarith only [slack,big,mass,congrArg (h*·) count]

theorem Apart.extreme (e : Apart A B) (p : 0 < q) (mass : A.count*B.count ≤ P)
    (big : reduced h q < earnings A B) :
    (A.count = h ∧ B.count = q ∨ A.count = q ∧ B.count = h) ∧
    (∀ i ∈ A.all, A.len i = B.count) ∧ (∀ j ∈ B.all, B.len j = A.count) := by
  obtain ⟨m,n,l,r,d,x,y,cost⟩ := e.saturated p mass big
  refine ⟨?_,x,y⟩
  by_cases u : A.count = h
  · exact Or.inl ⟨u,by omega⟩
  by_cases v : B.count = h
  · exact Or.inr ⟨by omega,v⟩
  by_cases a : ∀ i ∈ A.paired, 1 ≤ A.cost i
  · have := A.loss_cap a
    have := B.loss_nonneg
    omega
  push Not at a
  obtain ⟨i,hi,w⟩ := a
  have f : ∀ j ∈ B.paired, 1 ≤ B.cost j := by
    intro j hj
    have li := x _ (A.sub hi)
    have lj := y _ (B.sub hj)
    have z := e.meet _ hi _ hj (by omega) (by omega) (by omega)
    omega
  have := B.loss_cap f
  have := A.loss_nonneg
  omega

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι : Type*} {s t : Finset ι} {f : ι → ℤ}
variable {h q P m n d : ℤ} {A B : Track ι h q P}

theorem portion (s : Finset ι) (p : 0 < (s.card : ℤ)) (r : 1 < d) (dv : d ∣ (s.card : ℤ)) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card < s.card ∧ d*t.card = (s.card : ℤ) := by
  have a := Int.ediv_pos_of_pos_of_dvd p (show 0 ≤ d by omega) dv
  have b := Int.ediv_lt_of_lt_mul (b := (s.card : ℤ)) (by omega : 0 < d)
    (show (s.card : ℤ) < s.card*d by nlinarith only [p,r])
  obtain ⟨t,sub,c⟩ := exists_subset_card_eq
    (show ((s.card : ℤ)/d).toNat ≤ s.card by omega)
  exact ⟨t,sub,card_pos.mp (by omega),by omega,by
    rw [c,Int.toNat_of_nonneg a.le,Int.mul_ediv_cancel' dv]⟩

theorem no_factor (a : Atom f s) (cut : Cut s A.all B.all)
    (fa : ∀ i ∈ A.all, f i = B.count) (fb : ∀ j ∈ B.all, f j = -A.count)
    (r : 1 < d) (dv : d ∣ A.count) (dw : d ∣ B.count) : False := by
  obtain ⟨X,l,ne,lt,x⟩ := portion _ A.positive r dv
  obtain ⟨Y,u,_,rt,y⟩ := portion _ B.positive r dw
  have sep := disjoint_of_subset_left l (disjoint_of_subset_right u cut.sep)
  have zero : (∑ i ∈ X ∪ Y, f i) = 0 := by
    rw [sum_union sep,sum_eq_card_nsmul (f := f) (fun i hi => fa i (l hi)),
      sum_eq_card_nsmul (f := f) (fun i hi => fb i (u hi)),nsmul_eq_mul,nsmul_eq_mul,
      Track.count,Track.count,← x,← y]
    ring
  have eq := a.least _ (union_subset (l.trans cut.left) (u.trans cut.right))
    (ne.mono subset_union_left) zero
  have e := card_union_of_disjoint sep
  have k := card_union_of_disjoint cut.sep
  rw [cut.cover] at k
  rw [eq] at e
  omega

theorem homogeneous (a : Atom f s) (cut : Cut s A.all B.all)
    (fa : ∀ i ∈ A.all, f i = B.count) (fb : ∀ j ∈ B.all, f j = -A.count) :
    IsCoprime A.count B.count := by
  have l := Int.gcd_pos_of_ne_zero_left B.count A.positive.ne'
  have e : (A.count.gcd B.count : ℤ) = 1 := by
    by_contra d
    exact no_factor a cut fa fb (by omega : 1 < (A.count.gcd B.count : ℤ))
      (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  refine ⟨A.count.gcdA B.count,A.count.gcdB B.count,?_⟩
  rw [mul_comm,mul_comm _ B.count,← Int.gcd_eq_gcd_ab,e]

theorem Apart.improved (e : Apart A B) (p : 0 < q) (mass : A.count*B.count ≤ P)
    (bad : ¬ IsCoprime h q) (a : Atom f s) (cut : Cut s A.all B.all)
    (fa : ∀ i ∈ A.all, A.len i = f i) (fb : ∀ j ∈ B.all, B.len j = -f j) :
    earnings A B ≤ reduced h q := by
  by_contra! big
  obtain ⟨d,x,y⟩ := e.extreme p mass big
  have u := homogeneous a cut (fun i hi => (fa i hi).symm.trans (x i hi))
    (fun j hj => by have := fb j hj; have := y j hj; omega)
  apply bad
  rcases d with ⟨l,r⟩|⟨l,r⟩
  · simpa only [l,r] using u
  · simpa only [l,r] using u.symm

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι : Type*} {h q : ℤ} {s : Finset ι} {y g : ι → ℤ} {b : ι → Prop}

def cost (h q : ℤ) (y g : ι → ℤ) (b : ι → Prop) (i : ι) :=
  h+(if b i then q else 0)-max (y i) 0-g i

structure Priced (h q : ℤ) (s : Finset ι) (y g : ι → ℤ) (b : ι → Prop) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ cost h q y g b i
  single : ∀ i ∈ s, ¬ b i → |y i| ≤ h
  limit : ∀ i ∈ s, b i → |y i| ≤ h+q
  apart : ∀ i ∈ s, b i → 0 < y i → ∀ j ∈ s, b j → y j < 0 →
    y i-y j ≤ h+q ∧ -y j-h ≤ cost h q y g b i ∧ y i-h ≤ cost h q y g b j ∧
      (y i-y j = h+q → y i < h → -y j < h →
        1 ≤ cost h q y g b i + cost h q y g b j)

theorem cost_sum (h q : ℤ) (s : Finset ι) (y g : ι → ℤ) (b : ι → Prop) :
    (∑ i ∈ s, g i) = h*s.card+q*(s.filter b).card -
      (∑ i ∈ s, max (y i) 0) - (∑ i ∈ s, cost h q y g b i) := by
  unfold cost
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem Priced.bound (v : Priced h q s y g b) (a : Atom y s)
    (p : 0 < q) (l : q < h) (bad : ¬ IsCoprime h q) :
    (∑ i ∈ s, g i) ≤ reduced h q := by
  by_cases nz : ∀ i ∈ s, y i ≠ 0
  case neg =>
    push Not at nz
    obtain ⟨i,hi,z⟩ := nz
    rw [a.single hi z,sum_singleton]
    have e := v.nonneg _ hi
    have one : h+q ≤ reduced h q := by
      unfold reduced
      have t : 1 ≤ q := by omega
      have r : 2 ≤ h := by omega
      nlinarith only [p,l,t,r]
    unfold cost at e
    split at e <;> omega
  have c : Cut s (up s y) (down s y) := by
    constructor
    · ext i
      simp only [up,down,mem_filter,mem_union]
      by_cases hi : i ∈ s
      · have := nz _ hi; simp [hi]; omega
      · simp [hi]
    · exact disjoint_left.mpr fun _ hi hj =>
        (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
  have down_sum : (∑ i ∈ down s y, -y i) = weight s y := by
    rw [← up_neg]
    exact a.weight_neg
  let A : Track ι h q (weight s y) :=
    ⟨up s y,(up s y).filter b,y,cost h q y g b,filter_subset _ _,(a.both nz).1,
      fun i hi n => (abs_le.mp (v.single i (c.left hi)
        (fun h => n (mem_filter.mpr ⟨hi,h⟩)))).2,
      fun i hi => (abs_le.mp (v.limit i (c.left (mem_filter.mp hi).1) (mem_filter.mp hi).2)).2,
      fun i hi => v.nonneg i (c.left hi),rfl⟩
  let B : Track ι h q (weight s y) :=
    ⟨down s y,(down s y).filter b,(fun i => -y i),cost h q y g b,filter_subset _ _,
      (a.both nz).2,
      fun i hi n => neg_le.mp (abs_le.mp (v.single i (c.right hi)
        (fun h => n (mem_filter.mpr ⟨hi,h⟩)))).1,
      fun i hi => neg_le.mp (abs_le.mp (v.limit i (c.right (mem_filter.mp hi).1)
        (mem_filter.mp hi).2)).1,
      fun i hi => v.nonneg i (c.right hi),down_sum⟩
  have e : Apart A B := by
    have d : ∀ i ∈ A.paired, ∀ j ∈ B.paired,
        y i-y j ≤ h+q ∧ -y j-h ≤ cost h q y g b i ∧ y i-h ≤ cost h q y g b j ∧
        (y i-y j = h+q → y i < h → -y j < h →
          1 ≤ cost h q y g b i + cost h q y g b j) := by
      intro i hi j hj
      obtain ⟨u,r⟩ := mem_filter.mp hi
      obtain ⟨w,k⟩ := mem_filter.mp hj
      exact v.apart _ (c.left u) r (mem_filter.mp u).2 _ (c.right w) k (mem_filter.mp w).2
    exact ⟨fun i hi j hj => (by simpa only [A,B,sub_eq_add_neg] using (d i hi j hj).1),
      fun i hi j hj => (d i hi j hj).2.1,fun i hi j hj => (d i hi j hj).2.2.1,
      fun i hi j hj s => (d i hi j hj).2.2.2 (by simpa only [A,B,sub_eq_add_neg] using s)⟩
  refine le_trans ?_ (e.improved p a.mass bad a c (fun _ _ => rfl) (fun _ _ => rfl))
  apply le_of_eq
  have t : (∑ i ∈ up s y, max (y i) 0) = weight s y :=
    sum_congr rfl fun i hi => max_eq_left (mem_filter.mp hi).2.le
  have z : (∑ i ∈ down s y, max (y i) 0) = 0 :=
    sum_eq_zero fun i hi => max_eq_right (mem_filter.mp hi).2.le
  rw [← c.parts g,cost_sum h q (up s y) y g b,cost_sum h q (down s y) y g b,t,z]
  simp only [earnings,Track.count,Track.linked,Track.loss,A,B]
  ring

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι : Type*} {s t u : Finset ι} {x y : ι → ℤ} {k : ℤ}

def Allowed (x : ι → ℤ) (k : ℤ) (s : Finset ι) :=
  ∀ i ∈ s, x i = 0 ∨ x i = k ∨ x i = -k

def Shape (x : ι → ℤ) (k : ℤ) (t : Finset ι) :=
  (∃ i, t = {i} ∧ x i = 0) ∨ (∃ i j, t = {i,j} ∧ x i = k ∧ x j = -k)

def Earlier (x y : ι → ℤ) (t u : Finset ι) :=
  ∀ i ∈ t, ∀ j ∈ u, x i = x j → (0 < x i → y i ≤ y j) ∧ (x i < 0 → y j ≤ y i)

theorem earlier_first (k0 : 0 < k) (options : Allowed x k s)
    (z : ∑ i ∈ s, x i = 0) (ne : s.Nonempty) (y : ι → ℤ) :
    ∃ t ⊆ s, Shape x k t ∧ Earlier x y t s := by
  by_cases one : ∃ i ∈ s, x i = 0
  · obtain ⟨i,hi,e⟩ := one
    refine ⟨{i},singleton_subset_iff.mpr hi,Or.inl ⟨i,rfl,e⟩,?_⟩
    intro a ha j _ _
    rw [mem_singleton] at ha
    subst a
    exact ⟨fun p => by omega,fun p => by omega⟩
  push Not at one
  have pos : (up s x).Nonempty := by
    by_contra d
    have neg : ∀ i ∈ s, x i < 0 := by
      intro i hi
      have u : ¬0 < x i := fun p => d ⟨i,mem_filter.mpr ⟨hi,p⟩⟩
      have := one i hi
      omega
    exact (sum_neg neg ne).ne z
  have neg : (down s x).Nonempty := by
    by_contra d
    have p : ∀ i ∈ s, 0 < x i := by
      intro i hi
      have u : ¬x i < 0 := fun p => d ⟨i,mem_filter.mpr ⟨hi,p⟩⟩
      have := one i hi
      omega
    exact (sum_pos p ne).ne' z
  obtain ⟨i,hi,l⟩ := exists_min_image _ y pos
  obtain ⟨j,hj,r⟩ := exists_max_image _ y neg
  obtain ⟨a,p⟩ := mem_filter.mp hi
  obtain ⟨b,n⟩ := mem_filter.mp hj
  have il := options i a
  have jr := options j b
  refine ⟨{i,j},insert_subset a (singleton_subset_iff.mpr b),
    Or.inr ⟨i,j,rfl,by omega,by omega⟩,?_⟩
  intro v hv w hw eq
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact ⟨fun _ => l w (mem_filter.mpr ⟨hw,by omega⟩),fun h => by omega⟩
  · exact ⟨fun h => by omega,fun _ => r w (mem_filter.mpr ⟨hw,by omega⟩)⟩

theorem Shape.atom (shape : Shape x k t) (p : 0 < k) : Atom x t := by
  rcases shape with ⟨i,rfl,e⟩|⟨i,j,rfl,a,b⟩
  · refine ⟨singleton_nonempty _,by rw [sum_singleton,e],?_⟩
    intro u sub ne _
    exact eq_of_subset_of_card_le sub (by simpa using card_pos.mpr ne)
  have d : i ≠ j := by rintro rfl; omega
  refine ⟨insert_nonempty _ _,by rw [sum_insert (notMem_singleton.mpr d),sum_singleton,a,b,add_neg_cancel],?_⟩
  intro u sub ne zero
  by_cases hi : i ∈ u
  · by_cases hj : j ∈ u
    · exact Subset.antisymm sub (insert_subset hi (singleton_subset_iff.mpr hj))
    have eq : u = {i} := by
      refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.mpr hi)
      have f := sub hv
      simp only [mem_insert,mem_singleton] at f
      exact mem_singleton.mpr (f.resolve_right fun e => hj (e ▸ hv))
    rw [eq,sum_singleton] at zero
    omega
  · have eq : u = {j} := by
      apply eq_of_subset_of_card_le
      · intro v hv
        exact (mem_insert.mp (sub hv)).resolve_left fun e => hi (e ▸ hv)
      · simpa using card_pos.mpr ne
    rw [eq,sum_singleton] at zero
    omega

theorem sort_pairs (k0 : 0 < k) (options : Allowed x k s)
    (z : ∑ i ∈ s, x i = 0) (y : ι → ℤ) :
    ∃ B, Packets x s B ∧ (∀ t ∈ B, Shape x k t) ∧
      ∀ t ∈ B, ∀ u ∈ B, t ≠ u → Earlier x y t u ∨ Earlier x y u t := by
  induction eqS : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      exact ⟨∅,⟨by simp,by simp,by simp⟩,by simp,by simp⟩
    obtain ⟨t,sub,f,order⟩ := earlier_first k0 options z ne y
    have v := f.atom k0
    obtain ⟨B,b,shape,sort⟩ :=
      ih _ ((smaller sub v.nonempty).trans_eq eqS)
        (fun _ h => options _ (sdiff_subset h)) (remove_zero sub z v.zero) rfl
    have pre : ∀ u ∈ B, Earlier x y t u := fun u hu i hi j hj =>
      order i hi j (sdiff_subset (b.sub hu hj))
    refine ⟨insert t B,⟨?_,?_,?_⟩,?_,?_⟩
    · rw [biUnion_insert,b.cover,id_eq,union_comm,sdiff_union_of_subset sub]
    · intro u hu w hw d
      rcases mem_insert.mp hu with rfl|l <;> rcases mem_insert.mp hw with rfl|r
      · exact (d rfl).elim
      · exact disjoint_of_subset_right (b.sub r) disjoint_sdiff
      · exact disjoint_of_subset_left (b.sub l) sdiff_disjoint
      · exact b.separate l r d
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact v
      · exact b.small u h
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact f
      · exact shape u h
    · intro u hu w hw d
      rcases mem_insert.mp hu with rfl|l <;> rcases mem_insert.mp hw with rfl|r
      · exact (d rfl).elim
      · exact Or.inl (pre _ r)
      · exact Or.inr (pre _ l)
      · exact sort u l w r d

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι : Type*} {s t u : Finset ι} {x y g : ι → ℤ} {k h : ℤ}

def subtotal (f : ι → ℤ) (t : Finset ι) := ∑ i ∈ t, f i
def pair (t : Finset ι) := t.card = 2

def Distance (h q u v a b : ℤ) :=
  -h ≤ a ∧ a ≤ q ∧ -h ≤ b ∧ b ≤ q ∧ u = a-b ∧ v ≤ h+q-max a 0-max (-b) 0

def paid (h q u v : ℤ) := h+q-max u 0-v

theorem distances {q a b c d u v r z : ℤ} (x : Distance h q u v a b)
    (y : Distance h q r z c d) (l : q ≤ h) (p : 0 < u) (n : r < 0)
    (order : (a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b)) :
    u-r ≤ h+q ∧ -r-h ≤ paid h q u v ∧ u-h ≤ paid h q r z ∧
      (u-r = h+q → u < h → -r < h → 1 ≤ paid h q u v+paid h q r z) := by
  unfold Distance at x y
  unfold paid
  rcases order with e|e <;> omega

def Within (x y g : ι → ℤ) (h : ℤ) (s : Finset ι) :=
  ∀ i ∈ s, Mass h (x i,y i,g i)

theorem segment (fit : Within x y g h s) (p : 0 < k) (sub : t ⊆ s)
    (f : Shape x k t) (b : pair t) :
    ∃ i ∈ t, ∃ j ∈ t, x i = k ∧ x j = -k ∧
      Distance h (h-k) (subtotal y t) (subtotal g t) (y i) (-y j) := by
  rcases f with ⟨i,rfl,_⟩|⟨i,j,rfl,l,r⟩
  · simp [pair] at b
  have d : i ≠ j := by rintro rfl; omega
  have i0 : i ∈ ({i,j} : Finset ι) := mem_insert_self _ _
  have j0 : j ∈ ({i,j} : Finset ι) := mem_insert_of_mem (mem_singleton_self _)
  refine ⟨i,i0,j,j0,l,r,?_⟩
  have a := fit i (sub i0)
  have w := fit j (sub j0)
  simp only [Mass,l,r] at a w
  simp only [Distance,subtotal,sum_insert (notMem_singleton.mpr d),sum_singleton]
  omega

theorem lonely (fit : Within x y g h s) (p : 0 < k) (sub : t ⊆ s)
    (f : Shape x k t) (b : ¬ pair t) :
    |subtotal y t| ≤ h ∧ 0 ≤ cost h (h-k) (subtotal y) (subtotal g) pair t := by
  unfold cost
  rw [ite_eq_right b]
  rcases f with ⟨i,rfl,l⟩|⟨i,j,rfl,l,r⟩
  · have m := fit _ (singleton_subset_iff.mp sub)
    simp only [Mass,l] at m
    rw [subtotal,subtotal,sum_singleton,sum_singleton,abs_le]
    omega
  · have d : i ≠ j := by rintro rfl; omega
    exact (b (by rw [pair,card_insert_of_notMem (notMem_singleton.mpr d),card_singleton])).elim

theorem pair_cost (b : pair t) :
    cost h (h-k) (subtotal y) (subtotal g) pair t =
      paid h (h-k) (subtotal y t) (subtotal g t) := by rw [cost,ite_eq_left b,paid]

theorem pairing_price (fit : Within x y g h s) (p : 0 < k)
    {B : Finset (Finset ι)} (pack : Packets x s B)
    (shape : ∀ t ∈ B, Shape x k t)
    (order : ∀ t ∈ B, ∀ u ∈ B, t ≠ u → Earlier x y t u ∨ Earlier x y u t) :
    Priced h (h-k) B (subtotal y) (subtotal g) pair := by
  refine ⟨?_,fun t ht n => (lonely fit p (pack.sub ht) (shape _ ht) n).1,?_,?_⟩
  · intro t ht
    by_cases b : pair t
    · obtain ⟨i,_,j,_,_,_,e⟩ := segment fit p (pack.sub ht) (shape _ ht) b
      rw [pair_cost b]
      unfold Distance at e
      unfold paid
      omega
    · exact (lonely fit p (pack.sub ht) (shape _ ht) b).2
  · intro t ht b
    obtain ⟨i,_,j,_,_,_,e⟩ := segment fit p (pack.sub ht) (shape _ ht) b
    unfold Distance at e
    rw [abs_le]
    omega
  intro t ht b pos u hu c neg
  have d : t ≠ u := by rintro rfl; omega
  obtain ⟨i,hi,j,hj,li,rj,e⟩ := segment fit p (pack.sub ht) (shape _ ht) b
  obtain ⟨a,ha,z,hz,la,rz,f⟩ := segment fit p (pack.sub hu) (shape _ hu) c
  rw [pair_cost b,pair_cost c]
  refine distances e f (by omega) pos neg ?_
  rcases order _ ht _ hu d with l|l
  · exact Or.inl ⟨(l i hi a ha (by omega)).1 (by omega),
      neg_le_neg ((l j hj z hz (by omega)).2 (by omega))⟩
  · exact Or.inr ⟨(l a ha i hi (by omega)).1 (by omega),
      neg_le_neg ((l z hz j hj (by omega)).2 (by omega))⟩

theorem sorted_bound (a : Atom (fun i => (x i,y i)) s) (options : Allowed x k s)
    (fit : Within x y g h s) (p : 0 < k) (l : k < h) (bad : ¬ IsCoprime h (h-k)) :
    (∑ i ∈ s, g i) ≤ reduced h (h-k) := by
  have z := ((pair_zero _ _ _).mp a.zero).1
  obtain ⟨B,b,f,o⟩ := sort_pairs p options z y
  have v := pairing_price fit p b f o
  rw [← b.sum g]
  exact v.bound (b.labels a) (by omega) (by omega) bad

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

open QuotaPair

variable {G : Type} [AddCommGroup G] {h k z : ℤ} {d : ℕ}

theorem stride_cases {x : ℤ} (p : 0 < k) (b : |x| ≤ k) (dv : k ∣ x) :
    x = 0 ∨ x = k ∨ x = -k := by
  rw [abs_le] at b
  rcases lt_trichotomy x 0 with n|e|f
  · have := Int.le_of_dvd (neg_pos.mpr n) (dvd_neg.mpr dv)
    omega
  · exact Or.inl e
  · have := Int.le_of_dvd f dv
    omega

theorem coprime_diff (h k : ℤ) : IsCoprime h (h-k) ↔ IsCoprime h k := by
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a+b,-b,by linear_combination e⟩
  · rintro ⟨a,b,e⟩
    exact ⟨a+b,-b,by linear_combination e⟩

theorem reduced_pos (p : 0 < k) (l : k < h) : 0 ≤ reduced h (h-k) := by
  have a : 0 ≤ h-k := by omega
  unfold reduced
  nlinarith only [mul_self_nonneg h,mul_self_nonneg (h-k),
    mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) a]

theorem reduced_limit (cap : Cap G d) (p : 0 < k) (l : k < h) (bad : ¬ IsCoprime h k) :
    Limit (Stride G h k k) (d*reduced h (h-k)) := by
  let R := fun v : Point => fun g : ℤ =>
    Mass h (v.1,v.2,g) ∧ |v.1| ≤ k ∧ k ∣ v.1
  have b : Limit R (reduced h (h-k)) := by
    intro ι s w g a legal
    have z := show Atom (fun i => ((w i).1,(w i).2)) s from a
    apply sorted_bound z _ _ p l (fun e => bad ((coprime_diff h k).mp e))
    · exact fun i hi => stride_cases p (legal i hi).2.1 (legal i hi).2.2
    · exact fun i hi => (legal i hi).1
  have top := b.tag (reduced_pos p l) cap
  intro ι s v g a legal
  apply top ι s (regroup v) g a.regrouped
  intro j hj
  have e := legal _ hj
  simp only [Stride,Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,add_zero] at e
  exact e

theorem reduced_fills (cap : Cap G d) (p : 0 < k) (l : k < h) (bad : ¬ IsCoprime h k)
    (hz : 0 ≤ z) (e : (d : ℤ)*reduced h (h-k) ≤ z+1) : Fills (Stride G h k k) z :=
  (fills_iff_limit hz).mpr fun _ _ _ _ a f => (reduced_limit cap p l bad _ _ _ _ a f).trans e

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

open QuotaPair

variable {ι G : Type} [AddCommGroup G] {h k z c a b : ℤ} {d : ℕ}
variable {s : Finset ι} {p : ι → ℤ × ℤ × G}

def shear (k c : ℤ) (p : ι → ℤ × ℤ × G) (i : ι) :=
  (k*(p i).1,(p i).2.1+c*(p i).1,(p i).2.2)

theorem shear_zero (s : Finset ι) (p : ι → ℤ × ℤ × G) (hk : 0 < k) (c : ℤ) :
    (∑ i ∈ s, shear k c p i) = 0 ↔ (∑ i ∈ s, p i) = 0 := by
  let x := fun i => (p i).1
  let y := fun i => (p i).2.1
  let q := fun i => (p i).2.2
  change (∑ i ∈ s, (k*x i,y i+c*x i,q i)) = 0 ↔ (∑ i ∈ s, (x i,y i,q i)) = 0
  simp only [pair_zero,sum_add_distrib,← mul_sum,mul_eq_zero,or_iff_right hk.ne']
  by_cases e : (∑ i ∈ s, x i) = 0 <;> simp [e]

theorem Atom.shear (v : Atom p s) (hk : 0 < k) (c : ℤ) :
    Atom (QuotaMoves.shear k c p) s :=
  ⟨v.nonempty,(shear_zero _ _ hk c).mpr v.zero,
    fun t sub ne e => v.least t sub ne ((shear_zero _ _ hk c).mp e)⟩

theorem realize_turn (hd : 0 < d) (hk : 0 < k) (lt : k+1 < h) (turn : c = 0 ∨ c = 1)
    (cop : IsCoprime (h+c) (h-k-1)) :
    Realizes (Stride (ZMod d) h k k) (d*reduced h (h-k)) := by
  obtain ⟨a,b,bez⟩ := cop
  have hm : 1 ≤ h+c := by omega
  have hn : 1 ≤ h-k-1 := by omega
  let S := series d (h+c) (h-k-1)
  let p := tagged_sign d (h+c) (h-k-1) a b
  let f := fun _ : ℤ => (1:ℤ)
  let g : ℤ ⊕ ℕ → ℤ := Sum.elim (signs (1-c) (h-k)) (fun _ => h)
  let R := Finset.range S.card
  have atom : Atom p S := signed_atom hd hm hn bez
  have count : (∑ i ∈ S, f i) = (R.card : ℤ) := by simp [f,R]
  refine ⟨ℤ ⊕ ℕ,S.disjSum R,shear k c (bridge p f),g,(atom.boost count).shear hk c,?_,?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · change Stride (ZMod d) h k k (k*1,(p j).1+c*1,(p j).2) (signs (1-c) (h-k) j)
      simp only [Stride,Budget,increase,neutral,p,tagged_sign,Prod.fst_neg,Prod.snd_neg,
        signs,mul_one,abs_of_pos hk,dvd_refl,and_true]
      split_ifs <;> omega
    · change Stride (ZMod d) h k k (k*(-1),0+c*(-1),0) h
      simp only [Stride,Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,
        mul_neg,mul_one,abs_neg,abs_of_pos hk,dvd_neg,dvd_refl,and_true]
      omega
  · have card : (S.card : ℤ) = (d : ℤ)*((h+c)+(h-k-1)) := by
      have e := series_sum hd hm hn 1 1
      have l : signs 1 1 = fun _ => 1 := by funext i; simp [signs]
      rw [l,sum_const,nsmul_eq_mul,mul_one,mul_one,mul_one] at e
      exact e
    rw [sum_disjSum]
    change (∑ i ∈ series d (h+c) (h-k-1), signs (1-c) (h-k) i) + (∑ _i ∈ range S.card, h) = _
    rw [series_sum hd hm hn,sum_const,nsmul_eq_mul,card_range,card,reduced]
    rcases turn with e|e <;> rw [e] <;> ring

theorem reduced_exact (d : ℕ) [NeZero d] (hk : 0 < k) (lt : k < h) (bad : ¬ IsCoprime h k)
    (next : IsCoprime h (h-k-1) ∨ IsCoprime (h+1) (h-k-1)) (hz : 0 ≤ z) :
    Fills (Stride (ZMod d) h k k) z ↔ d*reduced h (h-k) ≤ z+1 := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have gap : k+1 < h := by
    by_contra! e
    have m : h-k = 1 := by omega
    exact bad ((coprime_diff h k).mp ⟨0,1,by rw [m]; ring⟩)
  apply threshold hz (reduced_limit (cyclic_cap d) hk lt bad)
  rcases next with u|v
  · exact realize_turn hd hk gap (Or.inl (rfl : (0:ℤ) = 0)) (by rwa [add_zero])
  · exact realize_turn hd hk gap (Or.inr (rfl : (1:ℤ) = 1)) v

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {F : κ → Finset κ} {i j : κ} {z w : ℤ}

structure Irreducible (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) : Prop where
  pos : 0 < P
  left : ∀ i ∈ s, 0 < a i
  right : ∀ j ∈ u, 0 < b j
  lsum : ∑ i ∈ s, a i = P
  rsum : ∑ j ∈ u, b j = P
  strict : ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
    X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u

theorem Irreducible.flip (e : Irreducible s a u b P) : Irreducible u b s a P where
  pos := e.pos
  left := e.right
  right := e.left
  lsum := e.rsum
  rsum := e.lsum
  strict := by
    intro X hx Y hy eq
    exact (e.strict _ hy _ hx eq.symm).imp And.symm And.symm

theorem positive_cut (pa : ∀ i ∈ s, 0 < a i) (sub : t ⊆ s) (miss : t ≠ s) :
    0 ≤ ∑ i ∈ t, a i ∧ (∑ i ∈ t, a i) < ∑ i ∈ s, a i := by
  have ne : (s \ t).Nonempty := by
    by_contra h
    exact miss (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)))
  have p := sum_pos (fun i hi => pa i (mem_sdiff.mp hi).1) ne
  exact ⟨sum_nonneg fun i hi => (pa i (sub hi)).le, by
    rw [← sum_sdiff sub]; exact lt_add_of_pos_left _ p⟩

theorem prefix_segment (q : Before u F) (pb : ∀ i ∈ u, 0 < b i) (total : ∑ i ∈ u, b i = P)
    (hi : i ∈ u) (hj : j ∈ u)
    (eq : (z + ∑ k ∈ F i, b k) % P = (w + ∑ k ∈ F j, b k) % P)
    (le : w ≤ z) (cap : z-w < P) :
    ∃ Y ⊆ u, j ∉ Y ∧ (i = j ∧ Y = ∅ ∨ i ∈ Y) ∧ (∑ k ∈ Y, b k) = z-w := by
  obtain ⟨Y,sub,miss,side,c,rel⟩ := q.cycle b hi hj
  rw [total,zsmul_eq_mul,Int.cast_id] at rel
  have rangeY := positive_cut pb sub (by rintro rfl; exact miss hj)
  rw [total] at rangeY
  refine ⟨Y,sub,miss,side,?_⟩
  have dz := Int.emod_add_mul_ediv (z + ∑ k ∈ F i, b k) P
  have dw := Int.emod_add_mul_ediv (w + ∑ k ∈ F j, b k) P
  let l := (w + ∑ k ∈ F j, b k) / P - (z + ∑ k ∈ F i, b k) / P + c
  have sep : (∑ k ∈ Y, b k) = z-w+P*l := by
    unfold l
    linarith only [dz,dw,eq,rel]
  have mod : (∑ k ∈ Y, b k) % P = (z-w) % P := by
    rw [sep,Int.add_mul_emod_self_left]
  rwa [Int.emod_eq_of_lt rangeY.1 rangeY.2,Int.emod_eq_of_lt (sub_nonneg.mpr le) cap] at mod

theorem prefix_step (q : Before u F) (pb : ∀ i ∈ u, 0 < b i) (total : ∑ i ∈ u, b i = P)
    (hi : i ∈ u) (hj : j ∈ u)
    (eq : (z + ∑ k ∈ F i, b k) % P = (w + ∑ k ∈ F j, b k) % P)
    (le : w < z) (cap : z-w < P) : b i ≤ z-w := by
  obtain ⟨Y,sub,_,side,r⟩ := prefix_segment q pb total hi hj eq le.le cap
  rcases side with v|v
  · rw [v.2,sum_empty] at r
    omega
  rw [← r]
  exact single_le_sum (f := b) (fun k hk => (pb k (sub hk)).le) v

theorem Irreducible.prefix_nested (e : Irreducible s a u b P) (q : Before u F)
    {X Y : Finset ι} (sub : Y ⊆ X) (bound : X ⊆ s) (miss : X ≠ s)
    (hi : i ∈ u) (hj : j ∈ u)
    (eq : ((∑ x ∈ X, a x) + ∑ k ∈ F i, b k) % P =
      ((∑ y ∈ Y, a y) + ∑ k ∈ F j, b k) % P) : X = Y ∧ i = j := by
  have x := positive_cut e.left bound miss
  rw [e.lsum] at x
  have ly : 0 ≤ ∑ y ∈ Y, a y := sum_nonneg fun k hk => (e.left _ (bound (sub hk))).le
  have r := sum_le_sum_of_subset_of_nonneg (f := a) sub fun k hk _ => (e.left _ (bound hk)).le
  obtain ⟨Z,l,missJ,side,d⟩ := prefix_segment q e.right e.rsum hi hj eq r (by omega)
  have rel : (∑ x ∈ X \ Y, a x) = ∑ z ∈ Z, b z := by
    rw [d,eq_sub_iff_add_eq]; exact sum_sdiff sub
  rcases e.strict _ (sdiff_subset.trans bound) _ l rel with h | h
  · refine ⟨Subset.antisymm (sdiff_eq_empty_iff_subset.mp h.1) sub,?_⟩
    exact side.elim And.left fun p => False.elim (notMem_empty _ (h.2 ▸ p))
  · exact (missJ (h.2.symm ▸ hj)).elim

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {X Y : Finset ι} {G : Finset (Finset ι × κ)} {c d : Finset ι × κ}

def Fits (a : ι → ℤ) (b : κ → ℤ) (c d : Finset ι × κ) : Prop :=
  d.1 ⊆ c.1 ∨ (0 < (∑ i ∈ c.1, a i) - (∑ i ∈ d.1, a i) ∧
    (∑ i ∈ c.1, a i) - (∑ i ∈ d.1, a i) < b c.2)

structure Board (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ)
    (G : Finset (Finset ι × κ)) : Prop where
  cut : ∀ c ∈ G, c.1 ⊆ s ∧ c.1 ≠ s
  index : ∀ c ∈ G, c.2 ∈ u
  compare : ∀ c ∈ G, ∀ d ∈ G, Fits a b c d ∨ Fits a b d c

def cell (a : ι → ℤ) (b : κ → ℤ) (P : ℤ) (F : κ → Finset κ) (c : Finset ι × κ) :=
  ((∑ i ∈ c.1, a i) + ∑ j ∈ F c.2, b j) % P

theorem Board.sep (e : Board s a u b G) (q : Irreducible s a u b P)
    {F : κ → Finset κ} (f : Before u F) (hc : c ∈ G) (hd : d ∈ G)
    (fit : Fits a b c d) (eq : cell a b P F c = cell a b P F d) : c = d := by
  obtain ⟨sc,mc⟩ := e.cut c hc
  rcases fit with sub|⟨lo,hi⟩
  · exact Prod.ext_iff.mpr (q.prefix_nested f sub sc mc (e.index _ hc) (e.index _ hd) eq)
  have x := positive_cut q.left sc mc
  rw [q.lsum] at x
  obtain ⟨sd,md⟩ := e.cut d hd
  have y := positive_cut q.left sd md
  unfold cell at eq
  have z := prefix_step f q.right q.rsum (e.index _ hc) (e.index _ hd) eq (by omega) (by omega)
  omega

theorem Board.bound (e : Board s a u b G) (q : Irreducible s a u b P) : (G.card : ℤ) ≤ P := by
  obtain ⟨F,f⟩ := before_exists u
  have inj : Set.InjOn (cell a b P F) (G : Set (Finset ι × κ)) := by
    intro c hc d hd eq
    rcases e.compare c hc d hd with l|r
    · exact e.sep q f hc hd l eq
    · exact (e.sep q f hd hc r eq.symm).symm
  have z : G.card ≤ (Ico (0:ℤ) P).card :=
    card_le_card_of_injOn (cell a b P F) (fun c _ =>
      mem_Ico.mpr ⟨Int.emod_nonneg _ q.pos.ne',Int.emod_lt_of_pos _ q.pos⟩) inj
  rw [Int.card_Ico,sub_zero] at z
  have := q.pos
  omega

theorem Board.empty (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) :
    Board s a u b ∅ := by constructor <;> simp

theorem Board.extend (e : Board s a u b G) (st : s ⊆ t)
    (sub : X ⊆ t) (miss : X ≠ t) {v : Finset κ} (vu : v ⊆ u)
    (fresh : ∀ c ∈ G, c.1 ≠ X)
    (join : ∀ c ∈ G, ∀ i ∈ v, Fits a b (X,i) c) :
    Board t a u b (G ∪ ({X} ×ˢ v)) ∧ (G ∪ ({X} ×ˢ v)).card = G.card+v.card := by
  have old : ∀ c ∈ G, c.1 ⊆ t ∧ c.1 ≠ t := by
    intro c hc
    obtain ⟨l,r⟩ := e.cut _ hc
    exact ⟨l.trans st,fun eq => r (Subset.antisymm l (eq.symm ▸ st))⟩
  have split : ∀ c ∈ G ∪ ({X} ×ˢ v), c ∈ G ∨ ∃ i ∈ v, c = (X,i) := by
    rintro ⟨Y,i⟩ hc
    rcases mem_union.mp hc with h|h
    · exact Or.inl h
    obtain ⟨eq,hi⟩ := mem_product.mp h
    exact Or.inr ⟨i,hi,Prod.ext (mem_singleton.mp eq) rfl⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro c hc
    rcases split _ hc with h|⟨i,_,rfl⟩
    · exact old _ h
    · exact ⟨sub,miss⟩
  · intro c hc
    rcases split _ hc with h|⟨i,hi,rfl⟩
    · exact e.index _ h
    · exact vu hi
  · intro c hc d hd
    rcases split _ hc with h|⟨i,hi,rfl⟩ <;> rcases split _ hd with g|⟨j,hj,rfl⟩
    · exact e.compare _ h _ g
    · exact Or.inr (join _ h _ hj)
    · exact Or.inl (join _ g _ hi)
    · exact Or.inl (Or.inl (Subset.refl _))
  have sep : Disjoint G ({X} ×ˢ v) :=
    disjoint_left.mpr fun c hc h => fresh _ hc (mem_singleton.mp (mem_product.mp h).1)
  rw [card_union_of_disjoint sep,card_product,card_singleton,one_mul]

theorem Board.grow (e : Board s a u b G) {i : ι} (hi : i ∉ s) :
    Board (insert i s) a u b (G ∪ ({s} ×ˢ u)) ∧
      (G ∪ ({s} ×ˢ u)).card = G.card+u.card :=
  e.extend (subset_insert _ _) (subset_insert _ _)
    (fun eq => hi (eq.symm ▸ mem_insert_self i s)) (Subset.refl _)
    (fun c hc => (e.cut c hc).2) (fun c hc _ _ => Or.inl (e.cut c hc).1)

theorem Board.base (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) :
    ∃ G, Board s a u b G ∧ G.card = s.card*u.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Board.empty ..,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G,e,c⟩ := ih
    obtain ⟨board,d⟩ := e.grow hi
    exact ⟨_,board,by rw [d,c,card_insert_of_notMem hi,add_mul,one_mul]⟩

theorem Board.turn (e : Board s a u b G) {i j : ι} (hi : i ∉ s)
    (hj : j ∉ insert i s) (p : a i < a j) :
    ∃ H, Board (insert j (insert i s)) a u b H ∧
      H.card = G.card+u.card+u.card+(u.filter fun k => a j-a i < b k).card := by
  have nj : j ∉ s := fun h => hj (mem_insert_of_mem h)
  have ne : i ≠ j := by rintro rfl; omega
  obtain ⟨first,eq1⟩ := e.grow hi
  obtain ⟨next,eq2⟩ := first.grow hj
  let v := u.filter fun k => a j-a i < b k
  have sub : insert j s ⊆ insert j (insert i s) :=
    insert_subset (mem_insert_self _ _) ((subset_insert _ _).trans (subset_insert _ _))
  have miss : insert j s ≠ insert j (insert i s) := by
    intro h
    have : i ∈ insert j s := h.symm ▸ mem_insert_of_mem (mem_insert_self i s)
    exact hi ((mem_insert.mp this).resolve_left ne)
  have old : ∀ c ∈ G ∪ ({s} ×ˢ u) ∪ ({insert i s} ×ˢ u), c.1 ⊆ s ∨ c.1 = insert i s := by
    intro c hc
    rcases mem_union.mp hc with l|r
    · rcases mem_union.mp l with h|h
      · exact Or.inl (e.cut _ h).1
      · exact Or.inl (mem_singleton.mp (mem_product.mp h).1).subset
    · exact Or.inr (mem_singleton.mp (mem_product.mp r).1)
  have fresh : ∀ c ∈ G ∪ ({s} ×ˢ u) ∪ ({insert i s} ×ˢ u), c.1 ≠ insert j s := by
    intro c hc h
    rcases old _ hc with l|l
    · exact nj (l (h.symm ▸ mem_insert_self j s))
    · have eq := h.symm.trans l
      have k : j ∈ insert i s := eq ▸ mem_insert_self j s
      exact hj k
  have join : ∀ c ∈ G ∪ ({s} ×ˢ u) ∪ ({insert i s} ×ˢ u), ∀ k ∈ v,
      Fits a b (insert j s,k) c := by
    intro c hc k hk
    rcases old _ hc with l|l
    · exact Or.inl (l.trans (subset_insert _ _))
    · right
      have z := (mem_filter.mp hk).2
      simp only [l,sum_insert hi,sum_insert nj]
      omega
  obtain ⟨board,d⟩ := next.extend (Subset.refl _) sub miss (filter_subset _ _) fresh join
  exact ⟨_,board,by rw [d,eq2,eq1]⟩

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {ds : List ℤ} {d : ℤ} {v : Finset κ}

inductive Switches (a : ι → ℤ) : Finset ι → List ℤ → Prop
  | nil (s : Finset ι) : Switches a s []
  | cons {s : Finset ι} {ds : List ℤ} {i j : ι} :
      Switches a s ds → i ∉ s → j ∉ insert i s → a i < a j →
      Switches a (insert j (insert i s)) ((a j-a i) :: ds)

def extra (u : Finset κ) (b : κ → ℤ) (ds : List ℤ) :=
  (ds.map fun d => (u.filter fun k => d < b k).card).sum

theorem Switches.board (sel : Switches a s ds) (u : Finset κ) (b : κ → ℤ) :
    ∃ G, Board s a u b G ∧ G.card = s.card*u.card+extra u b ds := by
  induction sel with
  | nil s => simpa only [extra,List.map_nil,List.sum_nil,Nat.add_zero] using Board.base s a u b
  | @cons s ds i j _ hi hj p ih =>
    obtain ⟨G,g,c⟩ := ih
    obtain ⟨H,z,eq⟩ := g.turn hi hj p
    refine ⟨H,z,?_⟩
    rw [eq,c,card_insert_of_notMem hj,card_insert_of_notMem hi]
    simp only [extra,List.map_cons,List.sum_cons,add_mul,one_mul]
    omega

theorem Irreducible.swap_bound (e : Irreducible s a u b P) (sel : Switches a s ds) :
    (s.card : ℤ)*u.card+extra u b ds ≤ P := by
  obtain ⟨G,g,c⟩ := sel.board u b
  have z := g.bound e
  rwa [c,Nat.cast_add,Nat.cast_mul] at z

theorem extra_lower (sub : v ⊆ u) (ds : List ℤ)
    (high : ∀ d ∈ ds, ∀ j ∈ v, d < b j) : ds.length*v.card ≤ extra u b ds := by
  induction ds with
  | nil => simp [extra]
  | cons d ds ih =>
    have l := ih fun d h => high d (List.mem_cons_of_mem _ h)
    have w : v ⊆ u.filter fun k => d < b k :=
      fun i hi => mem_filter.mpr ⟨sub hi,high d (List.mem_cons_self ..) i hi⟩
    have := card_le_card w
    simp only [extra,List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul] at l ⊢
    omega

theorem select_distinct (a : ι → ℤ) (s t : Finset ι) (sub : t ⊆ s) :
    ∃ ds : List ℤ, ∃ R ⊆ t, Switches a s ds ∧ t.card = R.card+2*ds.length ∧
      (∀ i ∈ R, ∀ j ∈ R, a i = a j) ∧
      (∀ d ∈ ds, ∃ i ∈ t, ∃ j ∈ t, d = a j-a i) := by
  induction eq : s.card using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    by_cases ordered : ∃ i ∈ t, ∃ j ∈ t, a i < a j
    · obtain ⟨i,hi,j,hj,p⟩ := ordered
      have ne : i ≠ j := by rintro rfl; omega
      have is := sub hi
      have js := sub hj
      have ri := mem_erase.mpr ⟨ne,is⟩
      have rt := mem_erase.mpr ⟨ne,hi⟩
      have bound : (t.erase j).erase i ⊆ (s.erase j).erase i :=
        erase_subset_erase _ (erase_subset_erase _ sub)
      have less := (card_erase_lt_of_mem ri).trans ((card_erase_lt_of_mem js).trans_eq eq)
      obtain ⟨xs,R,l,sel,c,same,inside⟩ := ih _ less _ _ bound rfl
      have u : (t.erase j).erase i ⊆ t := (erase_subset _ _).trans (erase_subset _ _)
      refine ⟨(a j-a i)::xs,R,l.trans u,?_,?_,same,?_⟩
      · have f := Switches.cons (i := i) (j := j) sel (notMem_erase _ _)
          (by rw [insert_erase ri]; exact notMem_erase _ _) p
        rwa [insert_erase ri,insert_erase js] at f
      · have := card_erase_add_one rt
        have := card_erase_add_one hj
        rw [List.length_cons]; omega
      intro d hd
      rcases List.mem_cons.mp hd with rfl|h
      · exact ⟨i,hi,j,hj,rfl⟩
      obtain ⟨k,hk,l',hl',e⟩ := inside _ h
      exact ⟨k,u hk,l',u hl',e⟩
    push Not at ordered
    exact ⟨[],t,Subset.refl _,Switches.nil _,by simp,
      fun i hi j hj => le_antisymm (ordered j hj i hi) (ordered i hi j hj),by simp⟩

theorem Irreducible.constant_part (e : Irreducible s a u b P)
    (sub : t ⊆ s) (right : v ⊆ u)
    (short : ∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ v, a j-a i < b k) :
    ∃ R ⊆ t, (∀ i ∈ R, ∀ j ∈ R, a i = a j) ∧
      ((t.card : ℤ)-R.card)*v.card ≤ 2*(P-(s.card : ℤ)*u.card) := by
  obtain ⟨ds,R,l,sel,c,same,inside⟩ := select_distinct a _ _ sub
  have bound := e.swap_bound sel
  have low : (ds.length : ℤ)*v.card ≤ extra u b ds := by
    rw [← Nat.cast_mul]
    apply Int.ofNat_le.mpr
    apply extra_lower right ds
    intro d hd
    obtain ⟨i,hi,j,hj,rfl⟩ := inside _ hd
    exact short i hi j hj
  refine ⟨R,l,same,?_⟩
  rw [c,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [low,bound]

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}

theorem Switches.take_pair {ds : List ℤ} {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ne : a i ≠ a j) (prev : Switches a ((s.erase i).erase j) ds) :
    ∃ d, (d = a i-a j ∨ d = a j-a i) ∧ Switches a s (d::ds) := by
  have diff : i ≠ j := by rintro rfl; contradiction
  have m := mem_erase.mpr ⟨diff.symm,hj⟩
  have n := mem_erase.mpr ⟨diff,hi⟩
  rcases lt_or_gt_of_ne ne with p|p
  · rw [erase_right_comm] at prev
    have z := Switches.cons (i := i) (j := j) prev (notMem_erase _ _)
      (by rw [insert_erase n]; exact notMem_erase _ _) p
    rw [insert_erase n,insert_erase hj] at z
    exact ⟨_,Or.inr rfl,z⟩
  · have z := Switches.cons (i := j) (j := i) prev (notMem_erase _ _)
      (by rw [insert_erase m]; exact notMem_erase _ _) p
    rw [insert_erase m,insert_erase hi] at z
    exact ⟨_,Or.inl rfl,z⟩

theorem Switches.match_all (a : ι → ℤ) {U W : Finset ι} (us : U ⊆ s) (ws : W ⊆ s)
    (room : U.card ≤ W.card) (ne : ∀ i ∈ U, ∀ j ∈ W, a i ≠ a j) :
    ∃ ds, Switches a s ds ∧ ds.length = U.card ∧
      ∀ d ∈ ds, ∃ i ∈ U, ∃ j ∈ W, d = a i-a j ∨ d = a j-a i := by
  induction U using Finset.induction_on generalizing s W with
  | empty => exact ⟨[],Switches.nil _,by simp,by simp⟩
  | @insert i U hi ih =>
    have a1 := ne i (mem_insert_self _ _)
    obtain ⟨j,hj⟩ := card_pos.mp ((card_pos.mpr (insert_nonempty i U)).trans_le room)
    have lt : U ⊆ (s.erase i).erase j := by
      intro k hk
      have f := ne k (mem_insert_of_mem hk) j hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,
        mem_erase.mpr ⟨by rintro rfl; contradiction,us (mem_insert_of_mem hk)⟩⟩
    have rt : W.erase j ⊆ (s.erase i).erase j := by
      intro k hk
      obtain ⟨d,h⟩ := mem_erase.mp hk
      have f := a1 _ h
      exact mem_erase.mpr ⟨d,mem_erase.mpr ⟨by rintro rfl; contradiction,ws h⟩⟩
    obtain ⟨ds,switch,c,g⟩ := ih lt rt (by
      rw [card_insert_of_notMem hi] at room
      have := card_erase_add_one hj; omega)
      (fun k hk l hl => ne k (mem_insert_of_mem hk) l (mem_of_mem_erase hl))
    obtain ⟨d,eq,sel⟩ := Switches.take_pair (us (mem_insert_self _ _)) (ws hj) (a1 _ hj) switch
    refine ⟨_,sel,by rw [List.length_cons,c,card_insert_of_notMem hi],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨_,mem_insert_self _ _,_,hj,eq⟩
    obtain ⟨k,hk,l,hl,e⟩ := g _ h
    exact ⟨k,mem_insert_of_mem hk,l,mem_of_mem_erase hl,e⟩

theorem Irreducible.product (e : Irreducible s a u b P) : (s.card : ℤ)*u.card ≤ P := by
  simpa [extra] using e.swap_bound (Switches.nil s)

theorem Irreducible.many (e : Irreducible s a u b P)
    (sub : t ⊆ s) (right : v ⊆ u)
    (short : ∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ v, a j-a i < b k)
    (slack : 4*(P-(s.card : ℤ)*u.card) < (t.card : ℤ)*v.card) :
    ∃ x, ∃ R ⊆ t, (∀ i ∈ R, a i = x) ∧ 0 < (R.card : ℤ) ∧
      ((t.card : ℤ)-R.card)*v.card ≤ P-(s.card : ℤ)*u.card := by
  obtain ⟨L,lt,same,first⟩ := e.constant_part sub right short
  have big : (t.card : ℤ) < 2*L.card := by
    by_contra! f
    have z := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α := ℤ) v.card)
    nlinarith only [z,slack,first]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < L.card by omega)
  let R := t.filter fun i => a i = a k
  have l : L ⊆ R := fun i hi => mem_filter.mpr ⟨lt hi,same i hi k hk⟩
  have c := card_le_card l
  have subR : R ⊆ t := filter_subset _ _
  have z : (t \ R).card + R.card = t.card := card_sdiff_add_card_eq_card subR
  obtain ⟨ds,sel,cn,kind⟩ := Switches.match_all a (sdiff_subset.trans sub) (subR.trans sub)
    (show (t \ R).card ≤ R.card by omega) (by
      intro i hi j hj
      obtain ⟨it,ir⟩ := mem_sdiff.mp hi
      exact fun h => ir (mem_filter.mpr ⟨it,h.trans (mem_filter.mp hj).2⟩))
  have bound := e.swap_bound sel
  have low : (ds.length : ℤ)*v.card ≤ extra u b ds := by
    rw [← Nat.cast_mul]
    apply Int.ofNat_le.mpr
    apply extra_lower right ds
    intro d hd j hj
    obtain ⟨i,hi,w,hw,eq⟩ := kind d hd
    have h := (mem_sdiff.mp hi).1
    rcases eq with rfl|rfl
    · exact short w (subR hw) i h j hj
    · exact short i h w (subR hw) j hj
  refine ⟨a k,R,subR,fun i hi => (mem_filter.mp hi).2,by omega,?_⟩
  rw [show (t.card : ℤ)-R.card = (ds.length : ℤ) by omega]
  omega

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}

def debit (b : κ → ℤ) (j : κ) (x : ℤ) (k : κ) := b k - if k = j then x else 0

theorem sum_debit (b : κ → ℤ) (j : κ) (x : ℤ) (u : Finset κ) :
    (∑ k ∈ u, debit b j x k) = (∑ k ∈ u, b k) - if j ∈ u then x else 0 := by
  simp [debit,sum_sub_distrib]

theorem Irreducible.left_pos (e : Irreducible s a u b P) : 0 < (s.card : ℤ) := by
  apply Nat.cast_pos.mpr
  rw [card_pos]
  by_contra h
  have z := e.lsum
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at z
  exact e.pos.ne z

theorem Irreducible.merge (e : Irreducible s a u b P) (hi : i ∈ s) (hj : j ∈ u)
    (less : a i < b j) : Irreducible (s.erase i) a u (debit b j (a i)) (P-a i) := by
  have hiP : b j ≤ P := e.rsum ▸ single_le_sum (f := b) (fun k hk => (e.right k hk).le) hj
  refine ⟨by omega,fun k hk => e.left _ (mem_of_mem_erase hk),?_,?_,?_,?_⟩
  · intro k hk
    unfold debit
    split
    · subst k; omega
    · simpa using e.right _ hk
  · rw [eq_sub_iff_add_eq,sum_erase_add _ _ hi,e.lsum]
  · rw [sum_debit,ite_eq_left hj,e.rsum]
  intro X hx Y hy eq
  have xs := hx.trans (erase_subset _ _)
  have miss : i ∉ X := fun h => notMem_erase _ _ (hx h)
  rw [sum_debit] at eq
  by_cases d : j ∈ Y
  · rw [ite_eq_left d] at eq
    have full : (∑ k ∈ insert i X, a k) = ∑ k ∈ Y, b k := by
      rw [sum_insert miss]; omega
    rcases e.strict _ (insert_subset hi xs) _ hy full with z|z
    · exact (nonempty_iff_ne_empty.mp (insert_nonempty _ _) z.1).elim
    · exact Or.inr ⟨(erase_insert miss).symm.trans (congrArg (fun t => t.erase i) z.1),z.2⟩
  · rw [ite_eq_right d,sub_zero] at eq
    rcases e.strict _ xs _ hy eq with z|z
    · exact Or.inl z
    · exact (d (z.2.symm ▸ hj)).elim

theorem Irreducible.absorb (e : Irreducible s a u b P)
    (sub : t ⊆ s) (same : ∀ i ∈ t, a i = x)
    (vu : v ⊆ u) (room : s.card-t.card ≤ v.card)
    (less : ∀ i ∈ s \ t, ∀ j ∈ v, a i < b j) :
    (u.card : ℤ) ≤ x := by
  induction eq : s.card using Nat.strong_induction_on generalizing s v b P with
  | ind n ih =>
    by_cases full : s = t
    · subst t
      have mass := e.lsum
      rw [sum_eq_card_nsmul same,nsmul_eq_mul] at mass
      exact le_of_mul_le_mul_left (e.product.trans_eq mass.symm) e.left_pos
    have d : ¬ s ⊆ t := fun h => full (Subset.antisymm h sub)
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr d
    obtain ⟨is,it⟩ := mem_sdiff.mp hi
    have z := card_sdiff_of_subset sub
    have p := (card_pos.mpr (show (s \ t).Nonempty from ⟨i,hi⟩)).trans_le (z.trans_le room)
    obtain ⟨j,hj⟩ := card_pos.mp p
    have step := e.merge is (vu hj) (less i hi j hj)
    have lt := card_erase_lt_of_mem is
    have ts : t ⊆ s.erase i := fun k hk =>
      mem_erase.mpr ⟨fun h => it (h ▸ hk),sub hk⟩
    have r : (s.erase i).card - t.card ≤ (v.erase j).card := by
      have := card_erase_add_one hj
      omega
    apply ih _ (lt.trans_eq eq) step ts ((erase_subset _ _).trans vu) r _ rfl
    intro l hl k hk
    obtain ⟨ls,lt'⟩ := mem_sdiff.mp hl
    obtain ⟨ne,kv⟩ := mem_erase.mp hk
    rw [debit,ite_eq_right ne,sub_zero]
    exact less _ (mem_sdiff.mpr ⟨mem_of_mem_erase ls,lt'⟩) _ kv

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}

theorem take_by_divisor (s : Finset ι) (px : 0 < x) (room : x < 2*(s.card : ℤ))
    (big : 1 < d) (dv : d ∣ x) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card < s.card ∧ d*t.card = x := by
  have l := Int.ediv_pos_of_pos_of_dvd px (show 0 ≤ d by omega) dv
  have e := Int.mul_ediv_cancel' dv
  have r : x/d < s.card := by
    have k := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ d by omega) l.le
    omega
  obtain ⟨t,sub,num⟩ := exists_subset_card_eq (show (x/d).toNat ≤ s.card by omega)
  exact ⟨t,sub,card_pos.mp (by omega),by omega,by rw [num,Int.toNat_of_nonneg l.le,e]⟩

theorem Irreducible.heavy (e : Irreducible s a u b P)
    (ts : t ⊆ s) (vu : v ⊆ u)
    (fs : ∀ i ∈ t, a i = x) (gs : ∀ j ∈ v, b j = y)
    (px : 0 < x) (py : 0 < y) (l : y < 2*(t.card : ℤ)) (r : x < 2*(v.card : ℤ)) :
    IsCoprime x y := by
  let d : ℤ := x.gcd y
  have ld : 0 < d := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left y px.ne')
  have one : d = 1 := by
    by_contra bad
    have big : 1 < d := by omega
    obtain ⟨X,xt,ne,lt,ex⟩ := take_by_divisor t py l big (Int.gcd_dvd_right x y)
    obtain ⟨Y,yv,_,_,ey⟩ := take_by_divisor v px r big (Int.gcd_dvd_left x y)
    have eq : (∑ i ∈ X, a i) = ∑ j ∈ Y, b j := by
      rw [sum_eq_card_nsmul (fun i hi => fs i (xt hi)),sum_eq_card_nsmul (fun j hj => gs j (yv hj)),
        nsmul_eq_mul,nsmul_eq_mul,← ex,← ey]
      ring
    rcases e.strict _ (xt.trans ts) _ (yv.trans vu) eq with h|h
    · exact ne.ne_empty h.1
    · exact (lt.trans_le (card_le_card ts)).ne (congrArg Finset.card h.1)
  refine ⟨x.gcdA y,x.gcdB y,?_⟩
  rw [mul_comm,mul_comm _ y,← Int.gcd_eq_gcd_ab]
  exact one

theorem Irreducible.flat (e : Irreducible s a u b P) (f : ∀ i ∈ s, a i = u.card)
    (small : ∀ j ∈ u, b j ≤ u.card) : ∀ j ∈ u, b j = s.card := by
  have mass := e.lsum
  rw [sum_eq_card_nsmul f,nsmul_eq_mul] at mass
  obtain ⟨x,R,sub,same,_,bound⟩ := e.flip.many
    (Subset.refl u) (Subset.refl s) (by
      intro i hi j hj k hk
      have := small j hj
      have := e.right i hi
      rw [f k hk]; omega) (by
      rw [mul_comm (u.card : ℤ),mass]
      linarith only [e.pos])
  rw [mul_comm (u.card : ℤ),mass] at bound
  have le : (u.card : ℤ)-R.card ≤ 0 :=
    le_of_mul_le_mul_right (bound.trans (by omega)) e.left_pos
  have full : R = u := eq_of_subset_of_card_le sub (by omega)
  subst R
  have eq := e.rsum
  rw [sum_eq_card_nsmul same,nsmul_eq_mul,← mass,mul_comm (s.card : ℤ)] at eq
  have h := mul_left_cancel₀ e.flip.left_pos.ne' eq
  exact fun j hj => (same j hj).trans h

theorem Irreducible.saturated (e : Irreducible s a u b P)
    (f : ∀ i ∈ s, a i = u.card) : ∀ j ∈ u, IsCoprime (u.card : ℤ) (b j) := by
  induction eq : s.card using Nat.strong_induction_on generalizing s b P with
  | ind n ih =>
    by_cases small : ∀ j ∈ u, b j ≤ u.card
    · have g := e.flat f small
      have p := e.left_pos
      have q := e.flip.left_pos
      have c := e.heavy (Subset.refl _) (Subset.refl _) f g q p (by omega) (by omega)
      intro j hj
      rw [g _ hj]
      exact c
    push Not at small
    obtain ⟨j,hj,h⟩ := small
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp e.left_pos)
    have m := e.merge hi hj (by rw [f _ hi]; exact h)
    have prev := ih _ ((card_erase_lt_of_mem hi).trans_eq eq) m
      (fun k hk => f k (mem_of_mem_erase hk)) rfl
    intro k hk
    have b0 := prev k hk
    rw [debit,f _ hi] at b0
    by_cases d : k = j
    · rw [ite_eq_left d] at b0
      obtain ⟨a',b',e'⟩ := b0
      exact ⟨a'-b',b',by rw [← e']; ring⟩
    · rwa [ite_eq_right d,sub_zero] at b0

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}

theorem sum_two_caps (sub : t ⊆ s) (l : ∀ i ∈ t, a i ≤ x)
    (r : ∀ i ∈ s \ t, a i ≤ y) :
    (∑ i ∈ s, a i) ≤ (t.card : ℤ)*x+((s.card : ℤ)-t.card)*y := by
  rw [← sum_sdiff sub,add_comm]
  exact add_le_add ((sum_le_sum l).trans_eq (by simp)) ((sum_le_sum r).trans_eq
    (by simp [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]))

structure Skew (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P d : ℤ)
    : Prop extends Irreducible s a u b P where
  order : (u.card : ℤ) ≤ s.card
  posD : 0 < d
  small : 14*d ≤ u.card
  quad : 2*d*d ≤ u.card
  upper : ∀ i ∈ s, a i ≤ (s.card : ℤ)-2
  lower : ∀ j ∈ u, b j ≤ (s.card : ℤ)+d

namespace Skew
variable (e : Skew s a u b P d)
include e

theorem mass : P-(s.card : ℤ)*(u.card : ℤ) ≤ (u.card : ℤ)*d := by
  have z := sum_le_sum e.lower
  rw [e.rsum,sum_const,nsmul_eq_mul] at z
  linarith only [z]

theorem first_test : 4*(P-(s.card : ℤ)*(u.card : ℤ)) < (u.card : ℤ)*((s.card : ℤ)-2*d) := by
  have np := e.toIrreducible.flip.left_pos
  have z := mul_lt_mul_of_pos_left
    (show 4*d < (s.card : ℤ)-2*d by have := e.small; have := e.order; have := e.posD; omega) np
  linarith only [z,e.mass]

theorem few {H t : ℤ} (high : 3*(u.card : ℤ) ≤ H*(d+3)) (ht : 0 ≤ t) (bound : t*H ≤ P-(s.card : ℤ)*(u.card : ℤ)) :
    4*t < (u.card : ℤ) := by
  have z := mul_le_mul_of_nonneg_left high ht
  have f := mul_le_mul_of_nonneg_right (bound.trans e.mass)
    (show 0 ≤ d+3 by have := e.posD; omega)
  have np := e.toIrreducible.flip.left_pos
  have lim : 4*(d*(d+3)) < 3*(u.card : ℤ) := by
    nlinarith only [e.small,e.quad,np]
  have p := mul_lt_mul_of_pos_left lim np
  apply lt_of_mul_lt_mul_left _ np.le
  linarith only [z,f,p]

theorem first : ∃ x, ∃ S ⊆ s, (∀ i ∈ S, a i = x) ∧
    4*((s.card : ℤ)-S.card) < (u.card : ℤ) ∧ 3*(u.card : ℤ) < 4*x ∧ 7*x ≤ 10*(u.card : ℤ) := by
  let V := u.filter fun j => (s.card : ℤ)-2 ≤ b j
  have vu : V ⊆ u := filter_subset _ _
  have order := e.order
  have np := e.toIrreducible.flip.left_pos
  have main := e.toIrreducible.product
  have high : 3*(u.card : ℤ) ≤ (V.card : ℤ)*(d+3) := by
    have rem : ∀ j ∈ u \ V, b j ≤ (s.card : ℤ)-3 := by
      intro j hj
      obtain ⟨k,l⟩ := mem_sdiff.mp hj
      have low : ¬ (s.card : ℤ)-2 ≤ b j := fun h => l (mem_filter.mpr ⟨k,h⟩)
      omega
    have u0 := sum_two_caps vu (fun j hj => e.lower j (vu hj)) rem
    rw [e.rsum] at u0
    linarith only [u0,main]
  have short : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ V, a j-a i < b k := by
    intro i hi j hj k hk
    have f := e.left i hi
    have g := e.upper j hj
    have t : (s.card : ℤ)-2 ≤ b k := (mem_filter.mp hk).2
    omega
  have slack : 4*(P-(s.card : ℤ)*(u.card : ℤ)) < (s.card : ℤ)*V.card := by
    by_contra! bad
    have l := mul_le_mul_of_nonneg_left high (show 0 ≤ (s.card : ℤ) by omega)
    have c := mul_le_mul_of_nonneg_right bad (show 0 ≤ d+3 by have := e.posD; omega)
    have f := mul_le_mul_of_nonneg_right e.mass (show 0 ≤ d+3 by have := e.posD; omega)
    have t := mul_lt_mul_of_pos_left
      (show 4*(d*(d+3)) < 3*(s.card : ℤ) by nlinarith only [e.small,e.quad,order,np]) np
    linarith only [l,c,f,t]
  obtain ⟨x,S,sub,same,pos,bound⟩ := e.toIrreducible.many (Subset.refl s) vu short slack
  have ct := card_le_card sub
  have few := e.few high (show 0 ≤ (s.card : ℤ)-S.card by omega) bound
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have xp : 0 < x := (e.left _ (sub hi)).trans_eq (same _ hi)
  have low : 3*(u.card : ℤ) < 4*x := by
    have l := sum_two_caps sub (fun j hj => (same j hj).le)
      (fun j hj => (e.upper j (mem_sdiff.mp hj).1).trans (show (s.card : ℤ)-2 ≤ (s.card : ℤ) by omega))
    rw [e.lsum] at l
    have c := mul_lt_mul_of_pos_left few e.toIrreducible.left_pos
    have f := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ct) xp.le
    apply lt_of_mul_lt_mul_left _ e.toIrreducible.left_pos.le
    linarith only [l,c,main,f]
  have lim : 7*x ≤ 10*(u.card : ℤ) := by
    have f := sum_le_sum_of_subset_of_nonneg (f := a) sub fun j hj _ => (e.left j hj).le
    rw [sum_eq_card_nsmul same,nsmul_eq_mul,e.lsum] at f
    have c := mul_le_mul_of_nonneg_right
      (show 3*(s.card : ℤ) ≤ 4*S.card by omega) xp.le
    have g := mul_le_mul_of_nonneg_left
      (show 14*d ≤ (s.card : ℤ) from e.small.trans order) np.le
    apply le_of_mul_le_mul_left _ e.toIrreducible.left_pos
    linarith only [e.mass,g,c,f]
  exact ⟨x,S,sub,same,few,low,lim⟩

end Skew

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}

namespace Skew
variable (e : Skew s a u b P d)
include e

theorem band : (u.card : ℤ)-2*d ≤ ((u.filter fun j => 2*(s.card : ℤ)-(u.card : ℤ) ≤ 2*b j).card : ℤ) := by
  let V := u.filter fun j => 2*(s.card : ℤ)-(u.card : ℤ) ≤ 2*b j
  have vu : V ⊆ u := filter_subset _ _
  have f : ∀ j ∈ u \ V, 2*b j ≤ 2*(s.card : ℤ)-(u.card : ℤ) := by
    intro j hj
    obtain ⟨w,k⟩ := mem_sdiff.mp hj
    exact (lt_of_not_ge (fun l => k (mem_filter.mpr ⟨w,l⟩))).le
  have z := sum_two_caps (a := fun j => 2*b j) vu
    (fun j hj => show 2*b j ≤ 2*((s.card : ℤ)+d) by have := e.lower j (vu hj); omega) f
  rw [← mul_sum,e.rsum] at z
  have r := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (card_le_card vu)) e.posD.le
  change (u.card : ℤ)-2*d ≤ (V.card : ℤ)
  apply le_of_mul_le_mul_left _ e.toIrreducible.flip.left_pos
  linarith only [z,e.toIrreducible.product,r]

theorem second (sub : t ⊆ s) (same : ∀ i ∈ t, a i = x)
    (few : 4*((s.card : ℤ)-t.card) < (u.card : ℤ)) (low : 3*(u.card : ℤ) < 4*x) :
    ∃ y, ∃ R ⊆ u, (∀ j ∈ R, b j = y) ∧ (s.card : ℤ) ≤ y ∧ 21*(R.card : ℤ) ≥ 16*(u.card : ℤ) := by
  let V := u.filter fun j => 2*(s.card : ℤ)-(u.card : ℤ) ≤ 2*b j
  have vu : V ⊆ u := filter_subset _ _
  have count : (u.card : ℤ)-2*d ≤ (V.card : ℤ) := e.band
  have order := e.order
  have pos := e.posD
  have rel := e.small
  have np := e.toIrreducible.flip.left_pos
  have nt : 3*(u.card : ℤ) < 4*(t.card : ℤ) := by omega
  have sig : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ t, b j-b i < a k := by
    intro i hi j hj k hk
    have near : 2*(s.card : ℤ)-(u.card : ℤ) ≤ 2*b i := (mem_filter.mp hi).2
    have z := e.lower _ (vu hj)
    rw [same k hk]; omega
  have slack : 4*(P-(u.card : ℤ)*(s.card : ℤ)) < (V.card : ℤ)*t.card := by
    have l := mul_le_mul_of_nonneg_left count (Nat.cast_nonneg (α := ℤ) t.card)
    have r := mul_lt_mul_of_pos_left nt (show 0 < (u.card : ℤ)-2*d by omega)
    have z := mul_lt_mul_of_pos_left (show 22*d < 3*(u.card : ℤ) by omega) np
    linarith only [l,r,z,e.mass]
  obtain ⟨y,R,rV,const,pr,h⟩ := e.toIrreducible.flip.many vu sub sig slack
  have ru := rV.trans vu
  have size : 0 ≤ (V.card : ℤ)-R.card := by have := card_le_card rV; omega
  have ct : 21*(R.card : ℤ) ≥ 16*(u.card : ℤ) := by
    have f := mul_le_mul_of_nonneg_left nt.le size
    have g : 3*((V.card : ℤ)-R.card) ≤ 4*d := by
      apply le_of_mul_le_mul_left _ np
      linarith only [f,h,e.mass]
    omega
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.cast_pos.mp pr)
  have near : 2*(s.card : ℤ)-(u.card : ℤ) ≤ 2*y := by
    have z := (mem_filter.mp (rV hl)).2
    rw [← const l hl]; exact z
  have high : (s.card : ℤ) ≤ y := by
    have gain : ∀ j ∈ u \ (V \ R), b j ≤ y := by
      intro j hj
      obtain ⟨ju,out⟩ := mem_sdiff.mp hj
      by_cases r : j ∈ R
      · exact (const _ r).le
      have l : ¬2*(s.card : ℤ)-(u.card : ℤ) ≤ 2*b j := fun z => out (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ju,z⟩,r⟩)
      omega
    have l := sum_two_caps (sdiff_subset.trans vu)
      (fun j hj => e.lower j (vu (mem_sdiff.mp hj).1)) gain
    rw [e.rsum,card_sdiff_of_subset rV,Nat.cast_sub (card_le_card rV)] at l
    have r := mul_le_mul_of_nonneg_left (show (s.card : ℤ)+d-y ≤ (t.card : ℤ) by omega) size
    apply le_of_mul_le_mul_left _ np
    linarith only [l,r,h]
  exact ⟨y,R,ru,const,high,ct⟩

theorem witness :
    ∃ i ∈ s, ∃ j ∈ u, (u.card : ℤ) ≤ a i ∧ (s.card : ℤ) ≤ b j ∧ IsCoprime (a i) (b j) := by
  obtain ⟨x,S,sub,same,few,low,high⟩ := e.first
  obtain ⟨y,R,ru,c,ym,ct⟩ := e.second sub same few low
  have mn := e.order
  have rel := e.small
  have np := e.toIrreducible.flip.left_pos
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < R.card by omega)
  have u0 := e.lower _ (ru hj)
  rw [c _ hj] at u0
  have nx := e.toIrreducible.absorb sub same ru (by omega) (by
    intro k hk l hl
    have := e.upper k (mem_sdiff.mp hk).1
    rw [c _ hl]; omega)
  refine ⟨i,sub hi,j,ru hj,?_⟩
  rw [same _ hi,c _ hj]
  exact ⟨nx,ym,e.toIrreducible.heavy sub ru same c (by omega) (by omega) (by omega) (by omega)⟩

end Skew

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

namespace OddCover

variable {S : Finset ℕ} {p q L H b : ℕ}

def Good (S : Finset ℕ) : Prop := ∀ p ∈ S, p.Prime ∧ 3 ≤ p

def free (S : Finset ℕ) (L H : ℕ) := (Ioc L H).filter fun i => ∀ p ∈ S, ¬ p ∣ i

def Covered (S : Finset ℕ) (L H : ℕ) := ∀ i ∈ Ioc L H, ∃ p ∈ S, p ∣ i

def base (S : Finset ℕ) : ℤ := ∏ p ∈ S, (p:ℤ)
def count (S : Finset ℕ) : ℤ := ∏ p ∈ S, ((p:ℤ)-1)

theorem Good.mono {T : Finset ℕ} (e : Good S) (h : T ⊆ S) : Good T :=
  fun p hp => e p (h hp)

theorem Good.bounds (e : Good S) : 0 < count S ∧ count S ≤ base S := by
  induction S using Finset.induction_on with
  | empty => simp [count,base]
  | @insert p S h ih =>
    obtain ⟨a,b⟩ := ih (e.mono (subset_insert ..))
    have t := (e p (mem_insert_self ..)).2
    simp only [count,base,prod_insert h] at a b ⊢
    exact ⟨mul_pos (by omega) a,mul_le_mul (by omega) b a.le (by omega)⟩

theorem Good.coprime (e : Good S) (hp : Nat.Prime p) (out : p ∉ S) :
    Nat.Coprime p (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S h ih =>
    have r : p ≠ q := fun a => out (mem_insert.mpr (Or.inl a))
    rw [prod_insert h]
    exact Nat.Coprime.mul_right ((Nat.coprime_primes hp (e q (mem_insert_self _ _)).1).mpr r)
      (ih (e.mono (subset_insert ..)) (fun m => out (mem_insert_of_mem m)))

theorem Good.product_le (e : Good S) {n : ℕ} (pos : 0 < n) (dv : ∀ p ∈ S, p ∣ n) :
    base S ≤ (n:ℤ) := by
  have z : (∏ p ∈ S, p) ∣ n := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S h ih =>
      have f := e.mono (subset_insert p S)
      rw [prod_insert h]
      exact (f.coprime (e p (mem_insert_self ..)).1 h).mul_dvd_of_dvd_of_dvd
        (dv _ (mem_insert_self ..)) (ih f (fun q hq => dv q (mem_insert_of_mem hq)))
  simpa only [base,Nat.cast_prod] using Int.ofNat_le.mpr (Nat.le_of_dvd pos z)

theorem Covered.empty (e : Covered S L H) : free S L H = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i h
  obtain ⟨f,k⟩ := mem_filter.mp h
  obtain ⟨p,hp,m⟩ := e i f
  exact k p hp m

theorem scale (e : Good S) (hp : Nat.Prime p) (out : p ∉ S) (L H : ℕ) :
    (free S (L/p) (H/p)).card = ((free S L H).filter fun i => p ∣ i).card := by
  apply card_bij (fun i _ => i*p)
  · intro i hi
    obtain ⟨h,d⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := mem_Ioc.mp h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hp.pos).mp l,(Nat.le_div_iff_mul_le hp.pos).mp r⟩,?_⟩,dvd_mul_left ..⟩
    intro q hq t
    have u := (e q hq).1
    have neq : q ≠ p := by rintro rfl; contradiction
    exact d _ hq ((u.dvd_mul.mp t).resolve_right
      (u.coprime_iff_not_dvd.mp ((Nat.coprime_primes u hp).mpr neq)))
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right hp.pos eq
  · intro j hj
    obtain ⟨h,d⟩ := mem_filter.mp hj
    obtain ⟨r,k⟩ := mem_filter.mp h
    obtain ⟨l,w⟩ := mem_Ioc.mp r
    refine ⟨j/p,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [Nat.div_mul_cancel d]; exact l),
        Nat.div_le_div_right w⟩,?_⟩,Nat.div_mul_cancel d⟩
    intro q hq m
    exact k q hq (m.trans ⟨p,(Nat.div_mul_cancel d).symm⟩)

theorem recur (e : Good S) (hp : Nat.Prime p) (out : p ∉ S) (L H : ℕ) :
    ((free (insert p S) L H).card : ℤ) =
      (free S L H).card - (free S (L/p) (H/p)).card := by
  have f : free (insert p S) L H = (free S L H).filter fun i => ¬ p ∣ i := by
    ext i; simp [free,and_assoc,and_comm,and_left_comm]
  rw [f,scale e hp out]
  have z := card_filter_add_card_filter_not (s := free S L H) (fun i => p ∣ i)
  omega

end OddCover

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

namespace OddCover

variable {S : Finset ℕ} {p q L H b : ℕ}

theorem residues (hp : 0 < p) (L H : ℕ) :
    |((H:ℤ)-L) - (p:ℤ)*((H/p:ℕ)-(L/p:ℕ) : ℤ)| ≤ (p:ℤ) := by
  have z := Nat.mod_lt H hp
  have w := Nat.mod_lt L hp
  have h := Nat.div_add_mod H p
  have l := Nat.div_add_mod L p
  rw [mul_sub,← Nat.cast_mul,← Nat.cast_mul,abs_le]
  omega

theorem estimates (e : Good S) (le : L ≤ H) :
    |base S*(free S L H).card - count S*((H:ℤ)-L)| ≤ ((2:ℤ)^S.card-1)*base S := by
  induction S using Finset.induction_on generalizing L H with
  | empty =>
    simp [base,free,count,Nat.card_Ioc,Nat.cast_sub le]
  | @insert p S h ih =>
    have f := e.mono (subset_insert ..)
    obtain ⟨hp,_⟩ := e p (mem_insert_self ..)
    have x := abs_le.mp (ih f le)
    have y := abs_le.mp (ih f (Nat.div_le_div_right (c := p) le))
    have z := abs_le.mp (residues hp.pos L H)
    have pp : 0 ≤ (p:ℤ) := by omega
    have prev := f.bounds
    have l := mul_le_mul_of_nonneg_left (sub_le_sub x.1 y.2) pp
    have r := mul_le_mul_of_nonneg_left (sub_le_sub x.2 y.1) pp
    have low := mul_le_mul_of_nonneg_left z.1 prev.1.le
    have high := mul_le_mul_of_nonneg_left z.2 prev.1.le
    have slack := mul_le_mul_of_nonneg_left prev.2 pp
    rw [show base (insert p S) = (p:ℤ)*base S by rw [base,prod_insert h]; rfl,
      show count (insert p S) = ((p:ℤ)-1)*count S by rw [count,prod_insert h]; rfl,
      recur f hp h,card_insert_of_notMem h,pow_succ,abs_le]
    constructor
    · linarith only [l,low,slack]
    · linarith only [r,high,slack]

theorem Covered.necessary (e : Covered S L H) (good : Good S) (le : L ≤ H) :
    ((H:ℤ)-L)*count S < (2:ℤ)^S.card*base S := by
  have z := (abs_le.mp (estimates good le)).1
  rw [e.empty,card_empty,Nat.cast_zero,mul_zero] at z
  linarith only [z,good.bounds.1,good.bounds.2]

def reach (b p : ℕ) := b/p+1

theorem reach_mul (p b : ℕ) : (reach b p-1)*p ≤ b := by
  rw [reach,Nat.add_sub_cancel]
  exact Nat.div_mul_le_self _ _

theorem hits (hp : p.Prime) (L b : ℕ) :
    ((Ioc L (L+(b+1))).filter fun i => p ∣ i).card ≤ reach b p := by
  have f : Good ∅ := by intro q h; simp at h
  have z := scale f hp (notMem_empty p) L (L+(b+1))
  simp only [free,notMem_empty,IsEmpty.forall_iff,implies_true,filter_true_of_mem,Nat.card_Ioc] at z
  rw [← z,reach]
  have n := Nat.lt_mul_div_succ L hp.pos
  have a := Nat.lt_mul_div_succ b hp.pos
  have l : (L+(b+1))/p < L/p+b/p+2 := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    nlinarith only [n,a]
  have t := Nat.zero_le (b/p)
  omega

theorem Covered.reach_sum (e : Covered S L (L+(b+1))) (good : Good S) :
    b+1 ≤ ∑ p ∈ S, reach b p := by
  let T := Ioc L (L+(b+1))
  have card : T.card = b+1 := by unfold T; rw [Nat.card_Ioc]; omega
  have sub : T ⊆ S.biUnion fun p => T.filter fun i => p ∣ i := by
    intro i hi
    obtain ⟨p,hp,t⟩ := e _ hi
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,t⟩⟩
  exact card.symm.le.trans ((card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun p hp => hits (good p hp).1 L b)))

end OddCover

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

namespace OddCover

variable {S : Finset ℕ} {p q L H b : ℕ}

def primeFloor (k : ℕ) : ℕ :=
  if k = 0 then 3 else if k = 1 then 5 else if k = 2 then 7 else if k = 3 then 11 else 13

def floorBase : ℕ → ℤ
  | 0 => 1
  | k+1 => (primeFloor k : ℤ)*floorBase k

def floorCount : ℕ → ℤ
  | 0 => 1
  | k+1 => ((primeFloor k : ℤ)-1)*floorCount k

def maxHits (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => reach b (primeFloor k)+maxHits b k

theorem floor_three (k : ℕ) : 3 ≤ primeFloor k := by unfold primeFloor; split_ifs <;> omega

theorem floor_positive (k : ℕ) : 0 < floorBase k ∧ 0 < floorCount k := by
  induction k with
  | zero => simp [floorBase,floorCount]
  | succ k ih =>
    have := floor_three k
    rw [floorBase,floorCount]
    exact ⟨mul_pos (by omega) ih.1,mul_pos (by omega) ih.2⟩

theorem Good.floor (e : Good S) (upper : ∀ i ∈ S, i < p)
    (hp : Nat.Prime p) (p3 : 3 ≤ p) : primeFloor S.card ≤ p := by
  have cr (i : ℕ) (f : i.Prime) (z : 3 ≤ i) (lim : i < 13) :
      i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 11 := by
    obtain ⟨l,r⟩ := f.odd_of_ne_two (by omega)
    have ne : i ≠ 9 := fun k => (by decide : ¬ Nat.Prime 9) (k ▸ f)
    omega
  by_cases big : 13 ≤ p
  · unfold primeFloor; split_ifs <;> omega
  have k := cr _ hp p3 (by omega)
  have t (i : ℕ) (hi : i ∈ S) := cr i (e i hi).1 (e i hi).2 ((upper i hi).trans (by omega))
  rcases k with rfl|rfl|rfl|rfl
  · have z : S = ∅ := eq_empty_of_forall_notMem fun i hi => (upper i hi).not_ge (e i hi).2
    simp [z,primeFloor]
  · have z : S ⊆ {3} := by
      intro i hi
      have := upper i hi; have := t i hi; simp; omega
    have u := card_le_card z
    rw [card_singleton] at u
    unfold primeFloor; split_ifs <;> omega
  · have z : S ⊆ {3,5} := by
      intro i hi
      have := upper i hi; have := t i hi; simp; omega
    have u := card_le_card z
    rw [show ({3,5} : Finset ℕ).card = 2 by decide] at u
    unfold primeFloor; split_ifs <;> omega
  · have z : S ⊆ {3,5,7} := by
      intro i hi
      have := upper i hi; have := t i hi; simp; omega
    have u := card_le_card z
    rw [show ({3,5,7} : Finset ℕ).card = 3 by decide] at u
    unfold primeFloor; split_ifs <;> omega

theorem ratio_mono {x y : ℤ} (x0 : 3 ≤ x) (xy : x ≤ y) :
    (x-1)^2*y ≤ x*(y-1)^2 := by
  have pos : 0 ≤ x*y-1 := by nlinarith only [x0,xy]
  linarith only [mul_nonneg (sub_nonneg.mpr xy) pos]

theorem Good.estimate (e : Good S) (b : ℕ) :
    floorBase S.card ≤ base S ∧
    floorCount S.card ^ 2 * base S ≤ floorBase S.card * count S ^ 2 ∧
    (∑ p ∈ S, reach b p) ≤ maxHits b S.card := by
  induction eq : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with emp|ne
    · subst S; rw [← eq]; simp [base,count,floorBase,floorCount,maxHits]
    obtain ⟨p,hp,high⟩ := exists_max_image S id ne
    let R := S.erase p
    have miss : p ∉ R := notMem_erase _ _
    have good := e.mono (erase_subset p S)
    have less : R.card < n := (card_erase_lt_of_mem hp).trans_eq eq
    obtain ⟨l,r,cap⟩ := ih _ less good rfl
    change floorBase R.card ≤ base R at l
    have upper : ∀ i ∈ R, i < p := fun i hi =>
      lt_of_le_of_ne (high i (mem_of_mem_erase hi)) (mem_erase.mp hi).1
    have p0 := floor_three R.card
    have low : primeFloor R.card ≤ p := good.floor upper (e p hp).1 (e p hp).2
    have k : (primeFloor R.card : ℤ) ≤ p := by omega
    have le : reach b p ≤ reach b (primeFloor R.card) := by
      unfold reach
      exact Nat.add_le_add_right (Nat.div_le_div_left low (by omega)) _
    have z : S = insert p R := (insert_erase hp).symm
    rw [← eq,z,card_insert_of_notMem miss,floorBase,floorCount,maxHits,sum_insert miss,
      show base (insert p R) = (p:ℤ)*base R by rw [base,prod_insert miss]; rfl,
      show count (insert p R) = ((p:ℤ)-1)*count R by rw [count,prod_insert miss]; rfl]
    have pr := (floor_positive R.card).1
    refine ⟨mul_le_mul k l pr.le (by omega),?_,Nat.add_le_add le cap⟩
    have g := ratio_mono (by omega) k
    have nz := good.bounds
    have f := mul_le_mul g r
      (mul_nonneg (sq_nonneg _) (nz.1.le.trans nz.2))
      (mul_nonneg (by omega) (sq_nonneg _))
    linarith only [f]

end OddCover

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

namespace OddCover

variable {S : Finset ℕ} {p q L H b : ℕ}

theorem few_factors {k : ℕ} (pos : 1 ≤ b) (small : k < 5) (e : b+1 ≤ maxHits b k) :
    14*(b:ℤ) < floorBase k ∧ 2*(b:ℤ)*b < floorBase k := by
  have f {n : ℤ} (d : (b:ℤ) ≤ n) : 2*(b:ℤ)*b ≤ 2*n*n := by
    have z := Int.natCast_nonneg b
    nlinarith only [mul_self_le_mul_self z d]
  have t : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl
  · simp [maxHits] at e
  · simp [maxHits,reach,primeFloor] at e
    omega
  · simp [maxHits,reach,primeFloor] at e
    have z := f (show (b:ℤ) ≤ 1 by omega)
    rw [show floorBase 2 = 15 by decide]; omega
  · simp [maxHits,reach,primeFloor] at e
    have z := f (show (b:ℤ) ≤ 6 by omega)
    rw [show floorBase 3 = 105 by decide]; omega
  · simp [maxHits,reach,primeFloor] at e
    have z := f (show (b:ℤ) ≤ 12 by omega)
    rw [show floorBase 4 = 1155 by decide]; omega

theorem many_factors {k : ℕ} (big : 5 ≤ k) :
    15015 ≤ floorBase k ∧ 2*((2:ℤ)^k)^2*floorBase k < (floorCount k)^2 := by
  induction k, big using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have l : primeFloor k = 13 := by unfold primeFloor; split_ifs <;> omega
    rw [floorBase,floorCount,l,pow_succ (2:ℤ) k]
    norm_num
    constructor
    · linarith only [ih.1]
    · nlinarith only [ih.2,sq_nonneg (floorCount k)]

theorem Covered.long (e : Covered S L (L+(b+1))) (good : Good S) (big : 5 ≤ S.card) :
    2*((b:ℤ)+1)^2 < base S := by
  have h := e.necessary good (by omega)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at h
  obtain ⟨_,r,_⟩ := good.estimate b
  obtain ⟨_,step⟩ := many_factors big
  have fp := floor_positive S.card
  have p := good.bounds
  have bp := p.1.trans_le p.2
  have y : 2*((2:ℤ)^S.card)^2*base S < count S^2 := by
    apply lt_of_mul_lt_mul_left _ fp.1.le
    have z := mul_lt_mul_of_pos_right step bp
    linarith only [r,z]
  have hp : 0 ≤ ((b:ℤ)+1)*count S := mul_nonneg (by omega) p.1.le
  have sq := mul_self_lt_mul_self hp h
  have c := mul_lt_mul_of_pos_right y bp
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (count S))
  linarith only [sq,c]

theorem Covered.both (e : Covered S L (L+(b+1))) (good : Good S) (pos : 1 ≤ b) :
    14*(b:ℤ) < base S ∧ 2*(b:ℤ)*b < base S := by
  obtain ⟨l,_,r⟩ := good.estimate b
  rcases lt_or_ge S.card 5 with small|big
  · have z := few_factors pos small ((e.reach_sum good).trans r)
    exact ⟨z.1.trans_le l,z.2.trans_le l⟩
  have k := (many_factors big).1.trans l
  have z : 2*(b:ℤ)*b < base S := by nlinarith only [e.long good big,Int.natCast_nonneg b]
  refine ⟨?_,z⟩
  by_cases t : b < 7
  · omega
  nlinarith only [z,show (7:ℤ) ≤ b by omega]

theorem odd_bound (n : ℕ) (np : 0 < n) (odd : ¬2 ∣ n) (pos : 1 ≤ b)
    (cover : ∀ i ∈ Ioc L (L+(b+1)), ¬Nat.Coprime n i) :
    14*(b:ℤ) < n ∧ 2*(b:ℤ)*b < n := by
  have good : Good n.primeFactors := by
    intro p hp
    obtain ⟨h,z,_⟩ := Nat.mem_primeFactors.mp hp
    have d : p ≠ 2 := fun k => odd (k ▸ z)
    exact ⟨h,by have := h.two_le; omega⟩
  have c : Covered n.primeFactors L (L+(b+1)) := by
    intro i hi
    obtain ⟨p,h,d⟩ := Nat.exists_prime_and_dvd (show n.gcd i ≠ 1 from cover _ hi)
    obtain ⟨l,r⟩ := Nat.dvd_gcd_iff.mp d
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨h,l,np.ne'⟩,r⟩
  have z := good.product_le np fun _ hp => Nat.dvd_of_mem_primeFactors hp
  have k := c.both good pos
  exact ⟨k.1.trans_le z,k.2.trans_le z⟩

end OddCover

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}

def Rect (m n p r : ℤ) := ∃ v w : ℤ, n ≤ v ∧ v ≤ p ∧ m ≤ w ∧ w ≤ r ∧ IsCoprime v w

theorem Rect.turn {m n p r : ℤ} (t : Rect m n p r) : Rect n m r p := by
  obtain ⟨v,w,l,h,k,g,c⟩ := t
  exact ⟨w,v,k,g,l,h,c.symm⟩

theorem cast_pair {a b : ℕ} (c : Nat.Coprime a b) : IsCoprime (a:ℤ) (b:ℤ) := by
  let x := (a:ℤ)
  let y := (b:ℤ)
  refine ⟨x.gcdA y,x.gcdB y,?_⟩
  change x.gcdA y*x+x.gcdB y*y = 1
  rw [mul_comm,mul_comm _ y,← Int.gcd_eq_gcd_ab]
  unfold x y
  rw [Int.gcd_natCast_natCast,Nat.coprime_iff_gcd_eq_one.mp c,Nat.cast_one]

theorem odd_window {m n p r : ℤ} (pos : 0 < n) (ord : n ≤ m)
    (left : n < p) (right : m < r) (bad : ¬Rect m n p r) :
    14*(r-m) ≤ n ∧ 2*(r-m)*(r-m) ≤ n := by
  let z := (r-m).toNat
  let L := (m-1).toNat
  obtain ⟨x,lo,hi,odd⟩ : ∃ x : ℕ, n ≤ x ∧ (x:ℤ) ≤ n+1 ∧ ¬2 ∣ x := by
    by_cases h : 2 ∣ n.toNat
    · exact ⟨n.toNat+1,by omega,by omega,by omega⟩
    exact ⟨n.toNat,by omega,by omega,h⟩
  have dz : (z:ℤ) = r-m := by unfold z; omega
  have l : (L:ℤ) = m-1 := by unfold L; omega
  have cover : ∀ j ∈ Ioc L (L+(z+1)), ¬Nat.Coprime x j := by
    intro j hj good
    obtain ⟨a,b⟩ := mem_Ioc.mp hj
    exact bad ⟨x,j,lo,by omega,by omega,by omega,cast_pair good⟩
  obtain ⟨u,v⟩ := OddCover.odd_bound x (by omega) odd (by omega) cover
  rw [dz] at u v
  omega

namespace Irreducible
variable {p r : ℤ} (e : Irreducible s a u b P)
include e

theorem peak : ∃ i ∈ s, (u.card : ℤ) ≤ a i := by
  by_contra! h
  have t := sum_lt_sum_of_nonempty (card_pos.mp (Nat.cast_pos.mp e.left_pos)) h
  rw [sum_const,nsmul_eq_mul,e.lsum] at t
  exact t.not_ge e.product

theorem fixed (cap : ∀ i ∈ s, a i ≤ (u.card : ℤ)) : ∀ i ∈ s, a i = (u.card : ℤ) := by
  intro i hi
  by_contra d
  have t := sum_lt_sum cap ⟨i,hi,lt_of_le_of_ne (cap _ hi) d⟩
  rw [e.lsum,sum_const,nsmul_eq_mul] at t
  exact t.not_ge e.product

theorem sorted_box (ord : (u.card : ℤ) ≤ (s.card : ℤ)) (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ r) :
    Rect (s.card : ℤ) (u.card : ℤ) p r := by
  obtain ⟨i,hi,xp⟩ := e.peak
  obtain ⟨j,hj,yq⟩ := e.flip.peak
  have p0 := xp.trans (ca i hi)
  have r0 := yq.trans (cb j hj)
  rcases eq_or_lt_of_le p0 with h|h
  · subst p
    exact ⟨(u.card : ℤ),b j,le_rfl,le_rfl,yq,cb _ hj,e.saturated (e.fixed ca) _ hj⟩
  rcases eq_or_lt_of_le r0 with k|k
  · subst r
    exact ⟨a i,(s.card : ℤ),xp,ca _ hi,le_rfl,le_rfl,(e.flip.saturated (e.flip.fixed cb) _ hi).symm⟩
  by_cases equal : (u.card : ℤ) = (s.card : ℤ)
  · exact ⟨(u.card : ℤ),(u.card : ℤ)+1,le_rfl,h.le,by omega,by omega,-1,1,by ring⟩
  by_cases near : (s.card : ℤ)-1 ≤ p
  · exact ⟨(s.card : ℤ)-1,(s.card : ℤ),by omega,near,le_rfl,k.le,-1,1,by ring⟩
  by_contra bad
  obtain ⟨l,g⟩ := odd_window e.flip.left_pos ord h k bad
  have t : Skew s a u b P (r-(s.card : ℤ)) :=
    ⟨e,ord,by omega,l,g,fun i hi => (ca _ hi).trans (by omega),
      fun j hj => (cb _ hj).trans (by omega)⟩
  obtain ⟨v,hv,w,hw,f,t',cop⟩ := t.witness
  exact bad ⟨a v,b w,f,ca _ hv,t',cb _ hw,cop⟩

theorem rectangle (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ r) : Rect (s.card : ℤ) (u.card : ℤ) p r := by
  rcases le_total (u.card : ℤ) (s.card : ℤ) with l|l
  · exact e.sorted_box l ca cb
  · exact (e.flip.sorted_box l cb ca).turn

end Irreducible

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

namespace OddCover

private theorem remove_twos (p : ℕ) (pos : 0 < p) :
    ∃ q : ℕ, 0 < q ∧ ¬2 ∣ q ∧ q ≤ p ∧ (2 ∣ p → 2*q ≤ p) ∧
    ∀ j : ℕ, ¬2 ∣ j → q.Coprime j → p.Coprime j := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases e : 2 ∣ p
    · obtain ⟨k,hk⟩ := e
      obtain ⟨q,pq,odd,le,_,step⟩ := ih k (by omega) (by omega)
      refine ⟨q,pq,odd,by omega,by omega,?_⟩
      intro j h g
      rw [hk]
      exact Nat.Coprime.mul_left (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))) (step j h g)
    exact ⟨p,pos,e,le_rfl,fun h => (e h).elim,fun _ _ h => h⟩

theorem even_bound {p m d : ℕ} (pp : 0 < p) (even : 2 ∣ p)
    (dp : 1 ≤ d) (cover : ∀ i : ℕ, m ≤ i → i ≤ m+d → ¬ Nat.Coprime p i) :
    6 ≤ p ∧ (3 ≤ d → 7*(d:ℤ) ≤ p ∧ (d:ℤ)*d+2*d ≤ 2*p) := by
  obtain ⟨q,pq,odd,_,half,step⟩ := remove_twos p pp
  have lim := half even
  let i := if 2 ∣ m then m+1 else m
  have shape : m ≤ i ∧ i ≤ m+1 ∧ ¬ 2 ∣ i := by unfold i; split <;> omega
  have q3 : 3 ≤ q := by
    by_contra! h
    have c : q.Coprime i := by rw [show q = 1 by omega]; exact Nat.coprime_one_left _
    exact cover i (by omega) (by omega) (step _ shape.2.2 c)
  refine ⟨by omega,?_⟩
  intro d3
  let k := (d-1)/2
  let L := (i+q)/2-1
  have k0 : 1 ≤ k ∧ d ≤ 2*k+2 ∧ 2*k+1 ≤ d := by unfold k; omega
  have start : 2*(L+1) = i+q := by unfold L; omega
  have lift : ∀ j ∈ Ioc L (L+(k+1)), ¬q.Coprime j := by
    intro j hj good
    obtain ⟨low,high⟩ := mem_Ioc.mp hj
    let t := 2*j-q
    have z : t+q = 2*j := by unfold t; omega
    have c : q.Coprime t := by
      apply Nat.coprime_add_self_right.mp
      rw [z]
      exact Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) good
    exact cover t (by omega) (by omega) (step _ (by omega) c)
  obtain ⟨weak,strong⟩ := odd_bound q pq odd k0.1 lift
  have sq := mul_self_le_mul_self (Nat.cast_nonneg (α := ℤ) d)
    (show (d:ℤ) ≤ 2*k+2 by omega)
  refine ⟨by omega,?_⟩
  by_cases small : k ≤ 3
  · have u := mul_le_mul_of_nonneg_left (show (d:ℤ) ≤ 8 by omega) (Nat.cast_nonneg (α := ℤ) d)
    omega
  nlinarith only [sq,strong,show 2*(q:ℤ) ≤ p by omega,
    show (d:ℤ) ≤ 2*k+2 by omega,show (4:ℤ) ≤ k by omega]

end OddCover

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {m n p r d E P : ℤ}

def MassRect (m n p r P : ℤ) :=
  ∃ x y : ℤ, n ≤ x ∧ x ≤ p ∧ m ≤ y ∧ y ≤ r ∧ IsCoprime x y ∧ P ≤ x*y

theorem MassRect.turn (t : MassRect m n p r P) : MassRect n m r p P := by
  obtain ⟨x,y,l,h,k,g,c,u⟩ := t
  exact ⟨y,x,k,g,l,h,c.symm,by rwa [mul_comm]⟩

def Sizes (m n p d E : ℤ) :=
  (6*d ≤ n ∧ d*d ≤ 2*n) ∨ (d ≤ 2 ∧ 5 ≤ n ∧ p ≤ n+d ∧ 8 ≤ m ∧
    (5*d < m ∨ m = 8 ∧ n = 5 ∧ d = 2 ∧ E ≤ 8))

theorem obstruct_row {x : ℤ} (np : 0 < n) (nx : n ≤ x) (xp : x ≤ p) (low : P ≤ m*x)
    (bad : ¬MassRect m n p (m+d) P) (i : ℕ) (l : m ≤ i) (u : (i:ℤ) ≤ m+d) :
    ¬ Nat.Coprime x.toNat i := by
  intro cop
  have h := cast_pair cop
  rw [Int.toNat_of_nonneg (by omega)] at h
  exact bad ⟨x,i,nx,xp,l,u,h,by
    rw [mul_comm]
    exact low.trans (mul_le_mul_of_nonneg_right l (by omega))⟩

theorem odd_row {x : ℤ} (np : 0 < n) (mp : 0 < m) (dp : 0 < d)
    (nx : n ≤ x) (xp : x ≤ p) (low : P ≤ m*x)
    (bad : ¬MassRect m n p (m+d) P) (odd : ¬2 ∣ x.toNat) :
    14*d < x ∧ 2*d*d < x := by
  let L := (m-1).toNat
  have h : ∀ i ∈ Ioc L (L+(d.toNat+1)), ¬Nat.Coprime x.toNat i := by
    intro i hi
    obtain ⟨il,ir⟩ := mem_Ioc.mp hi
    unfold L at il ir
    exact obstruct_row np nx xp low bad i (by omega) (by omega)
  have t := OddCover.odd_bound x.toNat (by omega) odd (by omega) h
  rwa [Int.toNat_of_nonneg dp.le,Int.toNat_of_nonneg (show 0 ≤ x by omega)] at t

theorem even_row (np : 0 < n) (mp : 0 < m) (dp : 0 < d)
    (np' : n < p) (low : P ≤ m*p) (bad : ¬MassRect m n p (m+d) P)
    (even : 2 ∣ p.toNat) :
    6 ≤ p ∧ (3 ≤ d → 7*d ≤ p ∧ d*d+2*d ≤ 2*p) := by
  have h : ∀ i : ℕ, m.toNat ≤ i → i ≤ m.toNat+d.toNat → ¬Nat.Coprime p.toNat i :=
    fun i l u => obstruct_row np np'.le le_rfl low bad i (by omega) (by omega)
  obtain ⟨l,r⟩ := OddCover.even_bound (by omega) even (by omega) h
  refine ⟨by omega,fun g => ?_⟩
  have z := r (by omega)
  rwa [Int.toNat_of_nonneg dp.le,Int.toNat_of_nonneg (show 0 ≤ p by omega)] at z

theorem no_eleven (np : 0 < n) (np' : n < p) (low : P ≤ m*p)
    (bad : ¬MassRect m n p (m+d) P) (upper : p ≤ m-2) (md : m ≤ 10)
    (high : 11 ≤ m+d) : False := by
  have z := obstruct_row np np'.le le_rfl low bad 11 (by omega) (by omega)
  have h : Nat.Prime 11 := by decide
  exact z ((h.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : p.toNat < 11))).symm)

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {m n p r d E P : ℤ}

theorem row_sizes (np : 0 < n) (dp : 0 < d) (np' : n < p) (upper : p ≤ m-2)
    (l : P < m*p) (r : P ≤ n*(m+d)) (bad : ¬MassRect m n p (m+d) (P+1)) :
    Sizes m n p d (P-m*n) := by
  have mp : 0 < m := by omega
  have grow {x : ℤ} (nx : n+d ≤ x) : P+1 ≤ m*x := by
    have z := mul_le_mul_of_nonneg_left nx mp.le
    have y := mul_lt_mul_of_pos_right (show n < m by omega) dp
    have : P < m*x := by linarith only [r,z,y]
    omega
  have enough {x : ℤ} (nx : n ≤ x) (xp : x ≤ p) (pay : P+1 ≤ m*x)
      (odd : ¬2 ∣ x.toNat) (cap : x ≤ n+d+1) : Sizes m n p d (P-m*n) := by
    obtain ⟨s,t⟩ := odd_row np mp dp nx xp pay bad odd
    rw [mul_assoc] at t
    left; omega
  by_cases far : n+d < p
  · by_cases e : 2 ∣ (n+d).toNat
    · exact enough (x := n+d+1) (by omega) (by omega) (grow (by omega)) (by omega) le_rfl
    · exact enough (by omega) far.le (grow le_rfl) e (by omega)
  by_cases e : 2 ∣ p.toNat
  · obtain ⟨p6,lim⟩ := even_row np mp dp np' (by omega) bad e
    by_cases many : 3 ≤ d
    · obtain ⟨k,o⟩ := lim many
      left; omega
    have n5 : 5 ≤ n := by
      by_contra! small
      rw [show n = 4 by omega] at r
      by_cases pay : P+1 ≤ m*5
      · have f := odd_row np mp dp (show n ≤ 5 by omega) (by omega : 5 ≤ p) pay bad (by decide)
        omega
      exact bad ⟨5,9,by omega,by omega,by omega,by omega,⟨2,-1,by decide⟩,by omega⟩
    refine Or.inr ⟨by omega,n5,by omega,by omega,?_⟩
    by_cases q : 5*d < m
    · exact Or.inl q
    have zero : m+d < 11 :=
      lt_of_not_ge (no_eleven np np' (by omega) bad upper (by omega))
    have h : m = 8 := by omega
    have g : n = 5 := by omega
    have z : p = 6 := by omega
    right
    rw [h,z] at l
    rw [h,g]
    omega
  exact enough np'.le le_rfl (by omega) e (by omega)

theorem Sizes.numeric (e : Sizes m n p d E) (dp : 0 < d) (np : n < p) (up : p ≤ m-2) :
    4*d ≤ m ∧ 2*d < n ∧ 5*n ≤ 6*(m-d) ∧ n < 2*(m-2*d) ∧
    d*d ≤ 2*n ∧ d*(d+3) < 3*n ∧ (4*d = m → E < n*d) := by
  rcases e with ⟨a,b⟩|⟨a,b,_,g,z⟩
  · have h : d*(d+3) < 3*n := by nlinarith only [a,b,dp]
    omega
  rcases show d = 1 ∨ d = 2 by omega with rfl|rfl <;> omega

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}
variable {p r : ℤ}

theorem Irreducible.protect (e : Irreducible s a u b P)
    (sub : t ⊆ s) (same : ∀ i ∈ t, a i = (u.card : ℤ))
    (vu : v ⊆ u) (room : s.card-t.card ≤ v.card)
    (less : ∀ i ∈ s \ t, ∀ j ∈ v, a i < b j) (hj : j ∈ u) (skip : j ∉ v) :
    IsCoprime (u.card : ℤ) (b j) := by
  induction eq : s.card using Nat.strong_induction_on generalizing s v b P with
  | ind n ih =>
    by_cases full : s = t
    · subst t; exact e.saturated same j hj
    have d : ¬ s ⊆ t := fun h => full (Subset.antisymm h sub)
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr d
    obtain ⟨is,it⟩ := mem_sdiff.mp hi
    have z := card_sdiff_of_subset sub
    have p := (card_pos.mpr (show (s \ t).Nonempty from ⟨i,hi⟩)).trans_le (z.trans_le room)
    obtain ⟨k,hk⟩ := card_pos.mp p
    have step := e.merge is (vu hk) (less i hi k hk)
    have lt := card_erase_lt_of_mem is
    have ts : t ⊆ s.erase i := fun l hl =>
      mem_erase.mpr ⟨fun h => it (h ▸ hl),sub hl⟩
    have r : (s.erase i).card - t.card ≤ (v.erase k).card := by
      have := card_erase_add_one hk
      omega
    have fresh : j ≠ k := fun h => skip (h.symm ▸ hk)
    have avoid : j ∉ v.erase k := fun h => skip (mem_of_mem_erase h)
    have short : ∀ l ∈ s.erase i \ t, ∀ w ∈ v.erase k, a l < debit b k (a i) w := by
      intro l hl w hw
      obtain ⟨ls,lt'⟩ := mem_sdiff.mp hl
      obtain ⟨ne,kv⟩ := mem_erase.mp hw
      rw [debit,ite_eq_right ne,sub_zero]
      exact less _ (mem_sdiff.mpr ⟨mem_of_mem_erase ls,lt'⟩) _ kv
    have res := ih _ (lt.trans_eq eq) step ts ((erase_subset _ _).trans vu) r short avoid rfl
    rwa [debit,ite_eq_right fresh,sub_zero] at res

theorem Irreducible.protected_max (e : Irreducible s a u b P)
    (sub : t ⊆ s) (same : ∀ i ∈ t, a i = (u.card : ℤ))
    (vu : v ⊆ u) (room : s.card-t.card < v.card)
    (less : ∀ i ∈ s \ t, ∀ j ∈ v, a i < b j)
    (left : (u.card : ℤ) ≤ p) (right : ∀ j ∈ u, b j ≤ r) :
    MassRect (s.card : ℤ) (u.card : ℤ) p r P := by
  obtain ⟨k,hk,top⟩ := exists_max_image u b (card_pos.mp (Nat.cast_pos.mp e.flip.left_pos))
  have lim := sum_le_sum top
  rw [sum_const,nsmul_eq_mul,e.rsum] at lim
  have bound : (s.card : ℤ) ≤ b k := by
    rw [mul_comm] at lim
    exact le_of_mul_le_mul_right (e.product.trans lim) e.flip.left_pos
  have h : s.card-t.card ≤ (v.erase k).card := by
    by_cases f : k ∈ v
    · have := card_erase_add_one f; omega
    · rw [erase_eq_of_notMem f]; omega
  have cop := e.protect sub same ((erase_subset _ _).trans vu) h
    (fun i hi j hj => less i hi j (mem_of_mem_erase hj)) hk (notMem_erase _ _)
  exact ⟨(u.card : ℤ),b k,le_rfl,left,bound,right _ hk,cop,lim⟩

end

end QuotaPair
end
