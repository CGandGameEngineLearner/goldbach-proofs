import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

open Finset
namespace PairArrival

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def V (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def J (k x : ℕ) := ((range k).filter (fun i => V i x % 2 = 1)).card
def F (z s x : ℕ) := V s x = z ∧ ∀ j : ℕ, j < s → V j x ≠ z
def unit (y : ℕ) := 0 < y ∧ y % 2 = 1 ∧ y % 3 ≠ 0
def safe (z x : ℕ) := ∀ k, V k z ≠ x

lemma step (k x : ℕ) : V (k+1) x = T (V k x) := rfl
lemma add (k i x : ℕ) : V (k+i) x = V i (V k x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,step,ih,step]
lemma J_step (k x : ℕ) : J (k+1) x = J k x + V k x % 2 := by
  rw [J,J,card_filter,card_filter,sum_range_succ]
  split <;> omega
lemma J_add (k i x : ℕ) : J (k+i) x = J k x + J i (V k x) := by
  induction i with
  | zero => simp [J]
  | succ i ih => rw [← Nat.add_assoc,J_step,ih,add,J_step i,Nat.add_assoc]
lemma J_rise {i j x : ℕ} (h : i < j) (ho : V i x % 2 = 1) : J i x < J j x := by
  have a : J (i+1) x ≤ J j x :=
    card_le_card (filter_subset_filter _ (range_mono h))
  rw [J_step,ho] at a
  exact a
lemma odd_unique {i j x : ℕ} (a : V i x % 2 = 1) (b : V j x % 2 = 1)
    (he : J i x = J j x) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((J_rise h a).ne he).elim
  · exact h
  · exact ((J_rise h b).ne he.symm).elim

lemma before {z x : ℕ} (s : safe z x) {t u : ℕ} (a : V t u = x) {j : ℕ} (h : j ≤ t) :
    V j u ≠ z := by
  intro e
  apply s (t-j)
  rw [← e,← add,Nat.add_sub_of_le h,a]

lemma safe_of {z x t u : ℕ} (s : safe z x) (a : V t u = x) : safe z u := by
  intro k he
  apply s (k+t)
  rw [add,he,a]

lemma even_step (x : ℕ) : T (2*x) = x := by simp [T]
lemma halve (m y : ℕ) : V m (2^m*y) = y := by
  induction m with
  | zero => simp [V]
  | succ m ih =>
    rw [pow_succ',mul_assoc,Nat.add_comm,add]
    change V m (T (2*(2^m*y))) = _
    rw [even_step,ih]

structure Leg (y b x : ℕ) : Prop where
  ok : unit x
  pos : 0 < b
  endp : V b x = y
  odd : J b x = 1
  mid : ∀ j, 0 < j → j < b → V j x % 2 = 0

lemma build {y b : ℕ} (hb : 0 < b) (h : 2^b*y % 9 = 4 ∨ 2^b*y % 9 = 7) :
    ∃ x, Leg y b x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [pow_succ',mul_assoc] at h
  let v := 2^d*y
  let x := (2*v - 1)/3
  have e : 2*v % 9 = 4 ∨ 2*v % 9 = 7 := h
  have hx : unit x := by unfold unit x; omega
  have a : T x = v := by rw [T,ite_eq_right (by have := hx.2.1; omega)];unfold x;omega
  have tail (j : ℕ) (hj : j ≤ d) : V (j+1) x = 2^(d-j)*y := by
    rw [Nat.add_comm,add]
    change V j (T x) = _
    rw [a]
    unfold v
    have q : 2^d*y = 2^j*(2^(d-j)*y) := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj]
    rw [q,halve]
  have mid (j : ℕ) (j0 : 0 < j) (jb : j < d+1) : V j x % 2 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0.ne'
    rw [tail j (by omega),show d-j = (d-j-1)+1 by omega,pow_succ',mul_assoc]
    omega
  refine ⟨x,hx,hb,by simpa using tail d le_rfl,?_,mid⟩
  have q : (range (d+1)).filter (fun i => V i x % 2 = 1) = {0} := by
    ext j
    rw [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨u,w⟩
      by_contra ne
      have := mid j (by omega) u
      omega
    · rintro rfl
      exact ⟨by omega,hx.2.1⟩
  rw [J,q,card_singleton]

lemma exclusive {y b c x w : ℕ} (a : Leg y b x) (d : Leg y c w) (h : b < c) :
    safe y x ∨ safe y w := by
  by_contra! ne
  obtain ⟨i,hi⟩ := not_forall.mp ne.1
  obtain ⟨j,hj⟩ := not_forall.mp ne.2
  replace hi := not_not.mp hi
  replace hj := not_not.mp hj
  have loop1 : V (i+b) y = y := by rw [add,hi,a.endp]
  have loop2 : V (j+c) y = y := by rw [add,hj,d.endp]
  have eq : x = V (c-b) w := by
    calc
      _ = V (j+c+i) y := by rw [add,loop2,hi]
      _ = V (i+b+j+(c-b)) y := by congr 1;omega
      _ = _ := by rw [add,add (i+b) j,loop1,hj]
  have u := d.mid (c-b) (by omega) (by have := a.pos;omega)
  rw [←eq,a.ok.2.1] at u
  contradiction

end PairArrival

namespace PairArrival

def ok (y b : ℕ) := 2^b*y % 9 = 4 ∨ 2^b*y % 9 = 7

lemma four {y : ℕ} (h : unit y) : ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
    a ≤ 4 ∧ b ≤ 6 ∧ c ≤ 10 ∧ d ≤ 12 ∧ ok y a ∧ ok y b ∧ ok y c ∧ ok y d := by
  have q := h.2.2
  have m : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases m with e|e|e|e|e|e
  · refine ⟨2,4,8,10,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;>
      unfold ok <;> rw [Nat.mul_mod, e] <;> decide
  · refine ⟨1,3,7,9,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;>
      unfold ok <;> rw [Nat.mul_mod, e] <;> decide
  · refine ⟨2,6,8,12,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;>
      unfold ok <;> rw [Nat.mul_mod, e] <;> decide
  · refine ⟨3,5,9,11,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;>
      unfold ok <;> rw [Nat.mul_mod, e] <;> decide
  · refine ⟨4,6,10,12,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;>
      unfold ok <;> rw [Nat.mul_mod, e] <;> decide
  · refine ⟨1,5,7,11,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;>
      unfold ok <;> rw [Nat.mul_mod, e] <;> decide

def start (z y e : ℕ) := (e = 4 ∧ y = z) ∨ (e = 0 ∧ safe z y)

def child (z y b x : ℕ) := Leg y b x ∧ safe z x

lemma distinct {y b c x w : ℕ} (a : Leg y b x) (d : Leg y c w) (h : b < c) (u : unit y) :
    x ≠ w := by
  rintro rfl
  have rise := J_rise h (by rw [a.endp];exact u.2.1 : V b x % 2 = 1)
  rw [a.odd,d.odd] at rise
  exact (Nat.lt_irrefl _ rise)

lemma three {z y e : ℕ} (h : unit y) (init : start z y e) :
    ∃ b c d x w v : ℕ, child z y b x ∧ child z y c w ∧ child z y d v ∧
      b < c ∧ c < d ∧ b ≤ 4+e ∧ c ≤ 6+e ∧ d ≤ 10+e := by
  obtain ⟨a,b,c,d,p,ab,bc,cd,ha,hb,hc,hd,A,B,C,D⟩ := four h
  obtain ⟨x,xp⟩ := build p A
  obtain ⟨w,wp⟩ := build (by omega) B
  obtain ⟨v,vp⟩ := build (by omega) C
  rcases init with ⟨rfl,rfl⟩|⟨rfl,s⟩
  · obtain ⟨u,up⟩ := build (by omega) D
    by_cases sx : safe y x
    · by_cases sw : safe y w
      · rcases exclusive vp up cd with sv|su
        · exact ⟨a,b,c,x,w,v,⟨xp,sx⟩,⟨wp,sw⟩,⟨vp,sv⟩,ab,bc,by omega,by omega,by omega⟩
        · exact ⟨a,b,d,x,w,u,⟨xp,sx⟩,⟨wp,sw⟩,⟨up,su⟩,ab,by omega,by omega,by omega,by omega⟩
      · exact ⟨a,c,d,x,v,u,⟨xp,sx⟩,⟨vp,(exclusive wp vp bc).resolve_left sw⟩,
          ⟨up,(exclusive wp up (by omega)).resolve_left sw⟩,by omega,cd,by omega,by omega,by omega⟩
    · exact ⟨b,c,d,w,v,u,⟨wp,(exclusive xp wp ab).resolve_left sx⟩,
        ⟨vp,(exclusive xp vp (by omega)).resolve_left sx⟩,
        ⟨up,(exclusive xp up (by omega)).resolve_left sx⟩,bc,cd,by omega,by omega,by omega⟩
  · exact ⟨a,b,c,x,w,v,⟨xp,safe_of s xp.endp⟩,⟨wp,safe_of s wp.endp⟩,
      ⟨vp,safe_of s vp.endp⟩,ab,bc,ha,hb,hc⟩

end PairArrival

open Finset
namespace PairArrival

def count (a b c : ℕ) := Nat.choose (a+(b+c)) a * Nat.choose (b+c) b

lemma pascal (a b : ℕ) (h : 0 < a+b) : Nat.choose (a+b) a =
    (if 0 < a then Nat.choose (a-1+b) (a-1) else 0) +
    (if 0 < b then Nat.choose (a+(b-1)) a else 0) := by
  cases a with
  | zero => simp [show 0 < b by omega]
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_pos,ite_true,Nat.add_sub_cancel]
      rw [show a+1+(b+1) = (a+1+b)+1 by omega,Nat.choose_succ_succ,show a+(b+1) = a+1+b by omega]

lemma parts (a b c : ℕ) (h : 0 < a+b+c) : count a b c =
    (if 0 < a then count (a-1) b c else 0) +
    (if 0 < b then count a (b-1) c else 0) +
    (if 0 < c then count a b (c-1) else 0) := by
  unfold count
  rw [pascal a (b+c) (by omega),add_mul,ite_mul,zero_mul,add_assoc]
  congr 1
  by_cases t : 0 < b+c
  · rw [ite_eq_left t,pascal b c t,mul_add,mul_ite,mul_ite,mul_zero]
    congr 1
    · split
      · rw [show b+c-1 = b-1+c by omega]
      · rfl
    · split
      · rw [show b+c-1 = b+(c-1) by omega]
      · rfl
  · simp [show b = 0 by omega,show c = 0 by omega]

def good (z y n m x : ℕ) := unit x ∧ (0 < n → safe z x) ∧
  ∃ t : ℕ, t ≤ m ∧ V t x = y ∧ J t x = n ∧ ∀ j, j < t → V j x ≠ z

def atOdd (n y x : ℕ) := ∃ t, V t x = y ∧ J t x = n

lemma append {z y n m w b x : ℕ} (hz : unit z)
    (leg : child z y b w) (u : good z w n m x) :
    good z y (n+1) (m+b) x ∧ atOdd n w x := by
  obtain ⟨v,_,t,ht,e,o,_⟩ := u
  refine ⟨⟨v,fun _ => safe_of leg.2 e,t+b,by omega,?_,?_,?_⟩,t,e,o⟩
  · rw [add,e,leg.1.endp]
  · rw [J_add,o,e,leg.1.odd]
  · intro j hj
    by_cases a : j ≤ t
    · exact before leg.2 e a
    · rw [show j = t + (j-t) by omega,add,e]
      intro he
      have r := leg.1.mid (j-t) (by omega) (by omega)
      rw [he,hz.2.1] at r
      contradiction

lemma separate {n u v : ℕ} {S L : Finset ℕ} (a : unit u) (b : unit v) (ne : u ≠ v)
    (s : ∀ x ∈ S, atOdd n u x) (l : ∀ x ∈ L, atOdd n v x) : Disjoint S L := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i,p,q⟩ := s x hx
  obtain ⟨j,r,h⟩ := l x hy
  have ij := odd_unique (by rw [p];exact a.2.1 : V i x % 2 = 1)
    (by rw [r];exact b.2.1 : V j x % 2 = 1) (q.trans h.symm)
  exact ne (p.symm.trans (ij ▸ r))

end PairArrival

open Finset
namespace PairArrival

def length (a b c : ℕ) := 4*a + 6*b + 10*c

/-- Count leaves even at a periodic target. Only the first reverse
step may need an extra allowance of four. -/
lemma tree (z : ℕ) (hz : unit z) (n a b c : ℕ) (eq : a+b+c = n)
    (y e : ℕ) (hy : unit y) (st : start z y e) :
    ∃ S : Finset ℕ, S.card = count a b c ∧ ∀ x ∈ S, good z y n (length a b c+e) x := by
  induction n generalizing a b c y e with
  | zero =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    refine ⟨{y},by simp [count],fun x hx => ?_⟩
    obtain rfl := mem_singleton.mp hx
    exact ⟨hy,by omega,0,Nat.zero_le _,rfl,by simp [J],by omega⟩
  | succ n ih =>
    obtain ⟨u,v,w,p,q,r,l₁,l₂,l₃,uv,vw,hu,hv,hw⟩ := three hy st
    have sub (t k j i d m : ℕ) (l : child z y d m)
        (nr : 0 < t → k+j+i = n) (sc : 0 < t → length k j i + d ≤ length a b c + e) :
        ∃ S : Finset ℕ, S.card = (if 0 < t then count k j i else 0) ∧
          (∀ x ∈ S, good z y (n+1) (length a b c+e) x) ∧
          (∀ x ∈ S, atOdd n m x) := by
      by_cases h : 0 < t
      · obtain ⟨S,hs,f⟩ := ih k j i (nr h) m 0 l.1.ok (Or.inr ⟨rfl,l.2⟩)
        refine ⟨S,by rw [ite_eq_left h,hs],fun x hx => ?_,fun x hx => (append hz l (f x hx)).2⟩
        obtain ⟨g,s,v',tv,dv,ov,pv⟩ := (append hz l (f x hx)).1
        exact ⟨g,s,v',by have := sc h;omega,dv,ov,pv⟩
      · exact ⟨∅,by simp [h],by simp,by simp⟩
    obtain ⟨A,sa,fa,aa⟩ := sub a (a-1) b c u p l₁ (by omega) (by unfold length;omega)
    obtain ⟨B,sb,fb,ab⟩ := sub b a (b-1) c v q l₂ (by omega) (by unfold length;omega)
    obtain ⟨C,sc,fc,ac⟩ := sub c a b (c-1) w r l₃ (by omega) (by unfold length;omega)
    have dab := separate l₁.1.ok l₂.1.ok (distinct l₁.1 l₂.1 uv hy) aa ab
    have dac := separate l₁.1.ok l₃.1.ok (distinct l₁.1 l₃.1 (uv.trans vw) hy) aa ac
    have dbc := separate l₂.1.ok l₃.1.ok (distinct l₂.1 l₃.1 vw hy) ab ac
    refine ⟨A ∪ B ∪ C,?_,?_⟩
    · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dac,dbc⟩),
        card_union_of_disjoint dab,sa,sb,sc,← parts a b c (by omega)]
    · intro x hx
      rcases mem_union.mp hx with l|l
      · exact (mem_union.mp l).elim (fa x) (fb x)
      · exact fc x l

theorem ancestors (z r : ℕ) (hz : unit z) (hr : 0 < r) :
    ∃ S : Finset ℕ, S.card = (4*r).choose (2*r) * (2*r).choose r ∧
      ∀ x ∈ S, unit x ∧ safe z x ∧ ∃ t ≤ 24*r+4, F z t x ∧ J t x = 4*r := by
  obtain ⟨S,a,b⟩ := tree z hz (4*r) (2*r) r r (by omega) z 4 hz (Or.inl ⟨rfl,rfl⟩)
  refine ⟨S,?_,fun x hx => ?_⟩
  · rw [a,count,show 2*r+(r+r) = 4*r by omega,show r+r = 2*r by omega]
  · obtain ⟨u,s,t,ht,et,ot,nt⟩ := b x hx
    unfold length at ht
    exact ⟨u,s (by omega),t,by omega,⟨et,nt⟩,ot⟩

end PairArrival

open Finset
namespace PairArrival

lemma lower (n x : ℕ) : 3 ^ J n x * x ≤ V n x * 2^n := by
  induction n with
  | zero => rw [show J 0 x = 0 by simp [J],pow_zero,pow_zero,one_mul,mul_one]; exact le_rfl
  | succ n ih =>
    rw [J_step,pow_add,mul_right_comm,step,pow_succ]
    have u : V n x * 3^(V n x % 2) ≤ T (V n x) * 2 := by
      rw [T]
      split
      · rename_i e
        rw [e]
        omega
      · rw [show V n x % 2 = 1 by omega,pow_one]
        omega
    calc
      _ ≤ V n x * 2^n * 3^(V n x % 2) := Nat.mul_le_mul_right _ ih
      _ = V n x * 3^(V n x % 2) * 2^n := by ring
      _ ≤ T (V n x) * 2 * 2^n := Nat.mul_le_mul_right _ u
      _ = _ := by ring

def meet (u : ℕ) := (3*u+1)/2

lemma merge (u : ℕ) (hu : u % 2=1) :
    V 3 (4*u) = meet u ∧ V 3 (4*u+1) = meet u ∧ J 3 (4*u) = 1 ∧ J 3 (4*u+1) = 1 := by
  have a : T (4*u) = 2*u := by unfold T;split <;> omega
  have b : T (4*u+1) = 2*(3*u+1) := by unfold T;split <;> omega
  have c : T u = meet u := by unfold T meet;split <;> omega
  have d : T (3*u+1) = meet u := by unfold T meet;split <;> omega
  have p (x : ℕ) : V 3 x = T (T (T x)) := rfl
  have j (x : ℕ) : J 3 x = x % 2 + T x % 2 + T (T x) % 2 := by
    rw [J_step,J_step,J_step]
    have q : J 0 x = 0 := by simp [J]
    rw [q,zero_add]
    rfl
  rw [p,p,j,j,a,b,even_step,even_step,c,d]
  omega

def base (y : ℕ) := if y % 3 = 1 then (4*y-1)/3 else (2*y-1)/3
def origin (y : ℕ) := 4 * base y

lemma bridge {y : ℕ} (h : unit y) : 0 < origin y ∧ origin y % 4 = 0 ∧
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 4 ∧ V j (origin y) = y ∧ V j (origin y+1) = y ∧
      J j (origin y) = 1 ∧ J j (origin y+1) = 1 := by
  obtain ⟨yp,_,hy⟩ := h
  unfold origin
  have u : base y % 2 = 1 := by unfold base;split <;> omega
  obtain ⟨a,b,c,d⟩ := merge (base y) u
  refine ⟨by omega,by omega,?_⟩
  by_cases p : y % 3=1
  · have w : meet (base y) = 2*y := by rw [meet,base,ite_eq_left p];omega
    refine ⟨3+1,by decide,le_rfl,?_⟩
    rw [step 3,step 3,J_step 3,J_step 3,a,b,c,d,w,even_step]
    omega
  · have w : meet (base y) = y := by rw [meet,base,ite_eq_right p];omega
    exact ⟨3,le_rfl,by decide,a.trans w,b.trans w,c,d⟩

lemma different {x y : ℕ} (hx : unit x) (hy : unit y) (he : origin x = origin y) : x = y := by
  obtain ⟨_,_,i,_,_,a,_,u,_⟩ := bridge hx
  obtain ⟨_,_,j,_,_,b,_,v,_⟩ := bridge hy
  rw [he] at a u
  have e := odd_unique (by rw [a];exact hx.2.1 : V i (origin y) % 2=1)
    (by rw [b];exact hy.2.1 : V j (origin y) % 2=1) (u.trans v.symm)
  rw [e] at a
  exact a.symm.trans b

lemma extend {z y t u j : ℕ} (s : safe z y) (f : F z t y) (a : V j u = y) :
    F z (j+t) u := by
  refine ⟨by rw [add,a,f.1],fun i hi => ?_⟩
  by_cases le : i ≤ j
  · exact before s a le
  · rw [show i = j + (i-j) by omega,add,a]
    exact f.2 _ (by omega)

end PairArrival

open Finset
namespace PairArrival

noncomputable def S (z r s : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (z * 2 ^ (24 * r + 8))).filter (fun x => x % 4 = 0 ∧
    3 ^ (4 * r + 1) * (x + 1) ≤ z * 2 ^ (24 * r + 8) ∧ F z s x ∧ F z s (x + 1) ∧
    J s x = 4 * r + 1 ∧ J s (x + 1) = 4 * r + 1)

lemma included {z r y t : ℕ} (h : unit y) (s : safe z y) (ht : t ≤ 24*r+4)
    (f : F z t y) (k : J t y = 4*r) :
    ∃ i ∈ Icc 3 (24*r+8), origin y ∈ S z r i := by
  classical
  obtain ⟨p,m,j,jl,ju,a,b,c,d⟩ := bridge h
  have e := extend s f a
  have g := extend s f b
  have u : J (j+t) (origin y) = 4*r+1 := by rw [J_add,a,c,k,Nat.add_comm]
  have v : J (j+t) (origin y+1) = 4*r+1 := by rw [J_add,b,d,k,Nat.add_comm]
  have w := lower (j+t) (origin y+1)
  rw [v,g.1] at w
  have bnd := w.trans (Nat.mul_le_mul_left z
    (Nat.pow_le_pow_right (by decide) (show j+t ≤ 24*r+8 by omega)))
  have wx : origin y + 1 ≤ 3^(4*r+1) * (origin y+1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨j+t,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [S,mem_filter,mem_Icc]
  exact ⟨⟨p,by omega⟩,m,bnd,e,g,u,v⟩

theorem result (z r : ℕ) (hz : 0 < z) (ho : z % 2=1) (hu : z % 3≠0) (hr : 0 < r) :
    ∃ s : ℕ, 3 ≤ s ∧ s ≤ 24*r+8 ∧
      Nat.choose (4*r) (2*r) * Nat.choose (2*r) r ≤ (24*r+6) * (S z r s).card := by
  obtain ⟨A,c,f⟩ := ancestors z r ⟨hz,ho,hu⟩ hr
  let I := Icc 3 (24*r+8)
  have a : (A.image origin).card = A.card :=
    card_image_iff.mpr fun _ hx _ hy e => different (f _ hx).1 (f _ hy).1 e
  have sub : A.image origin ⊆ I.biUnion (S z r) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨g,s,t,ht,w,o⟩ := f _ hy
    exact mem_biUnion.mpr (included g s ht w o)
  have ne : I.Nonempty := ⟨3,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨i,hi,b⟩ := exists_max_image I (fun j => (S z r j).card) ne
  refine ⟨i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,?_⟩
  rw [← c,← a]
  calc
    _ ≤ (I.biUnion (S z r)).card := card_le_card sub
    _ ≤ ∑ j ∈ I, (S z r j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ I, (S z r i).card := sum_le_sum b
    _ = _ := by
      have u : I.card = 24*r+6 := by unfold I;rw [Nat.card_Icc]; omega
      simp only [sum_const,u,nsmul_eq_mul,Nat.cast_id]

end PairArrival

theorem Conjectures.Collatz.ImagePairedArrivals : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let F : ℕ → ℕ → ℕ → Prop := fun z s x => V s x = z ∧ ∀ j : ℕ, j < s → V j x ≠ z; let S : ℕ → ℕ → ℕ → Finset ℕ := fun z r s => (Finset.Icc 1 (z * 2 ^ (24 * r + 8))).filter (fun x => x % 4 = 0 ∧ 3 ^ (4 * r + 1) * (x + 1) ≤ z * 2 ^ (24 * r + 8) ∧ F z s x ∧ F z s (x + 1) ∧ J s x = 4 * r + 1 ∧ J s (x + 1) = 4 * r + 1); ∀ z r : ℕ, 0 < z → z % 2 = 1 → z % 3 ≠ 0 → 0 < r → ∃ s : ℕ, 3 ≤ s ∧ s ≤ 24 * r + 8 ∧ Nat.choose (4 * r) (2 * r) * Nat.choose (2 * r) r ≤ (24 * r + 6) * (S z r s).card)) := by
  classical
  intro T V J F S z r hz ho hu hr
  obtain ⟨s,hs,ht,h⟩ := PairArrival.result z r hz ho hu hr
  have e : S z r s = PairArrival.S z r s := by
    ext x
    simp only [S,PairArrival.S,Finset.mem_filter]
    rfl
  exact ⟨s,hs,ht,by rw [e];exact h⟩
