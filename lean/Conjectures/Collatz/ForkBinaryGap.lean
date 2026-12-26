import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Find
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace Fl27
open Function Finset
def T (u : ℕ) := if u % 2 = 0 then u / 2 else (3 * u + 1) / 2
def X (x i : ℕ) := T^[i] x
def S (x n : ℕ) := Set.InjOn (X x) (Set.Iic n)
def R (x n : ℕ) := 0 < x ∧ S x n ∧ max x (X x n) ≤ 4 * min x (X x n) ∧
      (∀ i : ℕ, i ≤ n → min x (X x n) ≤ X x i)
def Pay (v : ℕ → ℤ) (B x n : ℕ) := 2 * (n : ℤ) + v (X x n) ≤ v x + (B : ℤ)
def Box (H x n : ℕ) := 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H)
def Small (H B : ℕ) := ∃ v : ℕ → ℤ, (∀ u : ℕ, 0 < u → u ≤ H → |v u| ≤ 2 * (H : ℤ)) ∧
        (∀ x n : ℕ, R x n → Box H x n → Pay v B x n)
def Prim (x p : ℕ) := 0 < x ∧ 0 < p ∧ X x p = x ∧ S x (p - 1)
def Global (B : ℕ) := ∃ v : ℕ → ℤ, ∀ x n : ℕ, R x n → Pay v B x n
def Cyc (x : ℕ) := ∃ p, 0 < p ∧ X x p = x
def InBox (H x : ℕ) := Cyc x ∧ ∀ i, X x i ≤ H

@[simp] lemma zero (x : ℕ) : X x 0 = x := rfl
lemma add (x i j : ℕ) : X x (i+j) = X (X x i) j := by
  unfold X
  rw [Nat.add_comm, iterate_add_apply]
lemma succ (x i : ℕ) : X x (i+1) = T (X x i) := add x i 1
lemma pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < X x i := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [succ]; unfold T; split <;> omega
end Fl27

namespace Fl27
open Function Finset
variable {x m n p i H B : ℕ}

def Frame (m p : ℕ) := Prim m p ∧ (∀ j, m ≤ X m j)

lemma shiftret (h : X x p = x) (i : ℕ) : X (X x i) p = X x i := by
  rw [← add, Nat.add_comm, add, h]

lemma baseprim (hx : 0 < x) (hc : Cyc x) : Prim x (minimalPeriod T x) := by
  obtain ⟨q,hq,he⟩ := hc
  have hp := IsPeriodicPt.minimalPeriod_pos hq (show IsPeriodicPt T q x from he)
  refine ⟨hx,hp,iterate_minimalPeriod,?_⟩
  intro i hi j hj hij
  change i ≤ _ at hi
  change j ≤ _ at hj
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := T) (x := x)
    (m := i) (n := j) (by omega) (by omega)).mp hij

lemma reduce (h : X x p = x) (i : ℕ) : X x (i % p) = X x i :=
  IsPeriodicPt.iterate_mod_apply (show IsPeriodicPt T p x from h) i

lemma frame_exists (hx : 0 < x) (hc : Cyc x) :
    ∃ m p i, Frame m p ∧ i < p ∧ X m i = x := by
  obtain ⟨q,hq,he⟩ := hc
  obtain ⟨j,hj,hl⟩ := exists_min_image (range q) (X x) ⟨0,mem_range.mpr hq⟩
  let m := X x j
  have hm : Prim m (minimalPeriod T m) :=
    baseprim (pos hx _) ⟨q,hq,shiftret he j⟩
  refine ⟨m,_,(q-j) % minimalPeriod T m,⟨hm,?_⟩,Nat.mod_lt _ hm.2.1,?_⟩
  · intro i
    have hw := hl _ (mem_range.mpr (Nat.mod_lt (j+i) hq))
    rw [reduce he,add] at hw
    exact hw
  · rw [reduce hm.2.2.1]
    unfold m
    rw [← add, Nat.add_sub_of_le (mem_range.mp hj).le,he]

lemma prim_uniq (a : Prim x p) (b : Prim x n) : p = n := by
  have ub {r t : ℕ} (h : Prim x r) (g : Prim x t) : r ≤ t := by
    by_contra! hlt
    have hx := h.2.2.2 (show t ≤ r-1 by omega) (show 0 ≤ r-1 by omega) g.2.2.1
    exact g.2.1.ne hx.symm
  exact le_antisymm (ub a b) (ub b a)

lemma frame_reach (h : Frame m p) (hi : i < p) (he : X m i = x) :
    X x (p-i) = m := by
  rw [← he, ← add,Nat.add_sub_of_le hi.le,h.1.2.2.1]

def Cost (x : ℕ) (z : ℤ) := ∃ m p i, Frame m p ∧ i < p ∧ X m i = x ∧
    z = if i = 0 then -(p : ℤ) else -2 * (i : ℤ)

noncomputable def cv (x : ℕ) : ℤ := by
  classical
  exact if h : ∃ z, Cost x z then h.choose else 0

lemma cv_eq (h : Frame m p) (hi : i < p) :
    cv (X m i) = if i = 0 then -(p : ℤ) else -2 * (i : ℤ) := by
  have hw : ∃ z, Cost (X m i) z := ⟨_,m,p,i,h,hi,rfl,rfl⟩
  unfold cv
  rw [dite_eq_left hw]
  obtain ⟨y,q,j,hq,hj,he,hz⟩ := hw.choose_spec
  have h₁ := h.2 (i+(q-j))
  rw [add,frame_reach hq hj he] at h₁
  have h₂ := hq.2 (j+(p-i))
  rw [add,frame_reach h hi he.symm] at h₂
  have ym := Nat.le_antisymm h₂ h₁
  subst y
  have ep := prim_uniq hq.1 h.1
  subst q
  have ji := h.1.2.2.2 (show j ≤ p-1 by omega) (show i ≤ p-1 by omega) he
  subst j
  exact hz

lemma cv_nonpos (hx : 0 < x) (hc : Cyc x) : cv x ≤ 0 := by
  obtain ⟨m,p,i,h,hi,rfl⟩ := frame_exists hx hc
  rw [cv_eq h hi]
  split <;> omega

lemma cv_pay (hx : 0 < x) (hc : Cyc x) (hr : R x n)
    (hh : ∀ m p i, Frame m p → i < p → X m i = x → p ≤ B) : Pay cv B x n := by
  obtain ⟨m,p,i,h,hi,rfl⟩ := frame_exists hx hc
  have hb := hh m p i h hi rfl
  have hp := h.1.2.1
  have hs := hr.2.1
  have hn : n < p := by
    by_contra! hle
    have e := hs (show p ≤ n by omega) (show 0 ≤ n by omega) (shiftret h.1.2.2.1 i)
    omega
  unfold Pay
  rw [cv_eq h hi,← add]
  by_cases hlt : i+n < p
  · rw [cv_eq h hlt]
    split <;> split <;> omega
  have e : X (X m i) (p-i) = m := frame_reach h hi rfl
  have hmin := hr.2.2.2 (p-i) (by omega)
  rw [e,← add] at hmin
  have hy : X m (i+n) = m := by
    rcases min_le_iff.mp hmin with hai | haj
    · have ei := h.1.2.2.2 (show i ≤ p-1 by omega) (show 0 ≤ p-1 by omega)
        (Nat.le_antisymm hai (h.2 i))
      omega
    · exact Nat.le_antisymm haj (h.2 _)
  have eq : n = p-i := hs (show n ≤ n by omega) (show p-i ≤ n by omega) (by rw [← add,hy,e])
  have hz := cv_eq h (show 0 < p from hp)
  rw [zero,ite_eq_left rfl] at hz
  rw [hy,hz]
  split <;> omega
end Fl27

namespace Fl27
open Finset
lemma necessity {H B : ℕ} {v : ℕ → ℤ}
    (hv : ∀ x n : ℕ, R x n → Box H x n → Pay v B x n)
    (x p : ℕ) (hx : Prim x p) (hb : Box H x (p-1)) : p ≤ B := by
  have hp := hx.2.1
  obtain ⟨k,hk,hmn⟩ := Finset.exists_min_image (range p) (X x)
    ⟨0,mem_range.mpr hp⟩
  have hkp := mem_range.mp hk
  let m := X x k
  have hm : 0 < m := pos hx.1 k
  let u := fun i : ℕ => if k+i < p then k+i else k+i-p
  have hu : ∀ i ≤ p-1, u i < p := by
    intro i hi
    unfold u
    split <;> omega
  have hrot : ∀ i ≤ p-1, X m i = X x (u i) := by
    intro i hi
    change X (X x k) i = _
    rw [← add]
    unfold u
    split
    · rfl
    · conv => lhs; arg 2; rw [show k+i = p+(k+i-p) by omega]
      rw [add x p, hx.2.2.1]
  have hlow (i : ℕ) (hi : i ≤ p-1) : m ≤ X m i := by
    rw [hrot i hi]
    exact hmn _ (mem_range.mpr (hu i hi))
  have hbox : Box H m (p-1) := by
    refine ⟨hm,fun i hi => ?_⟩
    rw [hrot i hi]
    exact hb.2 _ (Nat.le_sub_one_of_lt (hu i hi))
  have hs : S m (p-1) := by
    intro i hi j hj hij
    change i ≤ p-1 at hi
    change j ≤ p-1 at hj
    rw [hrot i hi,hrot j hj] at hij
    have heq := hx.2.2.2 (show u i ≤ p-1 from Nat.le_sub_one_of_lt (hu i hi))
      (show u j ≤ p-1 from Nat.le_sub_one_of_lt (hu j hj)) hij
    unfold u at heq
    split at heq <;> split at heq <;> omega
  let w := X m (p-1)
  have hw : m ≤ w := hlow _ le_rfl
  have hnext : X w 1 = m := by
    change X (X m (p-1)) 1 = m
    rw [← add, Nat.sub_add_cancel hp]
    change X (X x k) p = _
    rw [← add, Nat.add_comm k, add, hx.2.2.1]
  have hw' : 0 < w := hm.trans_le hw
  have ht : T w = m := hnext
  have hne : w ≠ m := by
    unfold T at ht
    split at ht <;> omega
  have hle : w ≤ 4*m := by
    unfold T at ht
    split at ht <;> omega
  have hr : R m (p-1) := by
    refine ⟨hm,hs,?_,?_⟩
    · change max m w ≤ 4 * min m w
      omega
    · exact fun i hi => (min_le_left _ _).trans (hlow i hi)
  have hr' : R w 1 := by
    refine ⟨hw',?_,?_,?_⟩
    · intro i hi j hj hij
      change i ≤ 1 at hi
      change j ≤ 1 at hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
      · rfl
      · exact (hne (hij.trans hnext)).elim
      · exact (hne (hij.symm.trans hnext)).elim
      · rfl
    · rw [hnext]
      omega
    · intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hb' : Box H w 1 := by
    refine ⟨hw',fun i hi => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
    · exact hbox.2 _ le_rfl
    · rw [hnext]
      exact hbox.2 0 (Nat.zero_le _)
  have h1 := hv _ _ hr hbox
  have h2 := hv _ _ hr' hb'
  change 2 * ((p-1 : ℕ) : ℤ) + v w ≤ v m + (B : ℤ) at h1
  unfold Pay at h2
  rw [hnext] at h2
  omega
end Fl27

namespace Fl27
open Finset

private lemma tail_bound {H x n : ℕ} (hs : S x n) (hb : Box H x n) : n ≤ H := by
  have h : (range (n+1)).card ≤ (range (H+1)).card := by
    apply card_le_card_of_injOn (X x)
    · intro i hi
      have hi' := mem_range.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (hb.2 i (by omega)))
    · intro i hi j hj h
      exact hs (Set.mem_Iic.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
        (Set.mem_Iic.mpr (Nat.le_of_lt_succ (mem_range.mp hj))) h
  simpa using h

private lemma tail_loop {H x N n i j : ℕ}
    (hb : Box H x N) (hij : i < j) (hin : i ≤ n) (hj : j ≤ N)
    (he : X x i = X x j) : InBox H (X x n) := by
  have shift (k : ℕ) : X x (i + k) = X x (j + k) := by
    rw [add, add, he]
  have bound (t : ℕ) : X x t ≤ H := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht : t ≤ N
      · exact hb.2 _ ht
      have eq : X x (i + (t - j)) = X x t := by
        rw [shift, Nat.add_sub_of_le (by omega : j ≤ t)]
      exact eq ▸ ih (i + (t - j)) (by omega)
  constructor
  · refine ⟨j-i, by omega, ?_⟩
    rw [← add, show n+(j-i) = j+(n-i) by omega, ← shift, Nat.add_sub_of_le hin]
  · intro t
    rw [← add]
    exact bound _

private lemma tail_append {H x n m : ℕ} (hb : Box H x n)
    (hc : ¬ InBox H (X x n)) (gs : S (X x n) m) (gb : Box H (X x n) m) :
    S x (n+m) ∧ Box H x (n+m) := by
  have bb : Box H x (n+m) := by
    refine ⟨hb.1, fun i hi => ?_⟩
    by_cases hn : i ≤ n
    · exact hb.2 _ hn
    have h := gb.2 (i-n) (by omega)
    rwa [← add, Nat.add_sub_of_le (by omega : n ≤ i)] at h
  have ne : ∀ i j : ℕ, i < j → j ≤ n+m → X x i ≠ X x j := by
    intro i j hij hj he
    by_cases hi : i ≤ n
    · exact hc (tail_loop bb hij hi hj he)
    have he' : X (X x n) (i-n) = X (X x n) (j-n) := by
      rwa [← add, ← add, Nat.add_sub_of_le (by omega : n ≤ i),
        Nat.add_sub_of_le (by omega : n ≤ j)]
    have eq := gs (Set.mem_Iic.mpr (by omega : i-n ≤ m))
      (Set.mem_Iic.mpr (by omega : j-n ≤ m)) he'
    omega
  refine ⟨?_, bb⟩
  intro i hi j hj he
  obtain h|h|h := lt_trichotomy i j
  · exact (ne i j h hj he).elim
  · exact h
  · exact (ne j i h hi he.symm).elim

lemma tail (H : ℕ) : ∃ u : ℕ → ℕ, (∀ x, u x ≤ H) ∧ ∀ x n,
    ¬ InBox H x → S x n → Box H x n → n ≤ u x ∧
    (¬ InBox H (X x n) → n + u (X x n) ≤ u x) := by
  classical
  let A := fun x => insert 0 ((range (H+1)).filter fun t => S x t ∧ Box H x t)
  have hA (x : ℕ) : (A x).Nonempty := ⟨0, mem_insert_self ..⟩
  let u := fun x => (A x).max' (hA x)
  have mu (x : ℕ) : u x ∈ A x := max'_mem _ _
  have le (x n : ℕ) (hs : S x n) (hb : Box H x n) : n ≤ u x := by
    apply le_max'
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (tail_bound hs hb)), hs, hb⟩)
  refine ⟨u, ?_, ?_⟩
  · intro x
    rcases mem_insert.mp (mu x) with e | h
    · omega
    · exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  intro x n _ hs hb
  refine ⟨le x n hs hb, fun hc => ?_⟩
  rcases mem_insert.mp (mu (X x n)) with e | h
  · rw [e, Nat.add_zero]
    exact le x n hs hb
  · obtain ⟨gs, gb⟩ := (mem_filter.mp h).2
    obtain ⟨js, jb⟩ := tail_append hb hc gs gb
    exact le _ _ js jb

end Fl27

namespace Fl27
open Finset Function
variable {H B x n p : ℕ}

lemma fit_len (h : Prim x p) (hb : Box H x (p-1)) : p ≤ H := by
  have hp := h.2.1
  have he : (range p).card ≤ (Icc 1 H).card := by
    apply card_le_card_of_injOn (X x)
    · intro i hi
      exact mem_Icc.mpr ⟨pos h.1 _,hb.2 i (by have := mem_range.mp hi; omega)⟩
    · intro i hi j hj e
      exact h.2.2.2 (show i ≤ p-1 by have := mem_range.mp hi; omega)
        (show j ≤ p-1 by have := mem_range.mp hj; omega) e
  simpa using he

lemma on_frame {m i : ℕ} (h : Frame m p) (hi : i < p) (he : X m i = x)
    (hx : InBox H x) : Box H m (p-1) := by
  refine ⟨h.1.1,fun j _ => ?_⟩
  have hs := hx.2 (p-i+j)
  rw [add,frame_reach h hi he] at hs
  exact hs

lemma inbox_next (hx : InBox H x) (n : ℕ) : InBox H (X x n) := by
  obtain ⟨⟨p,hp,he⟩,hs⟩ := hx
  exact ⟨⟨p,hp,shiftret he n⟩,fun j => (add x n j) ▸ hs (n+j)⟩

theorem small_iff (H B : ℕ) :
    Small H B ↔ (∀ x p, Prim x p → Box H x (p-1) → p ≤ B) := by
  classical
  constructor
  · rintro ⟨v,_,hv⟩
    exact necessity hv
  intro hill
  obtain ⟨u,hu,ht⟩ := tail H
  let v (x : ℕ) : ℤ := if InBox H x then cv x else 2 * (u x : ℤ)
  refine ⟨v,?_,?_⟩
  · intro x hx _
    unfold v
    rw [abs_le]
    split
    next hc =>
      obtain ⟨m,p,i,h,hi,he⟩ := frame_exists hx hc.1
      have hb := fit_len h.1 (on_frame h hi he hc)
      rw [← he,cv_eq h hi]
      split <;> omega
    next => have := hu x; omega
  intro x n hr hb
  by_cases hy : InBox H x
  · have h := cv_pay hr.1 hy.1 hr (B := B)
      (fun m p i hf hi he => hill m p hf.1 (on_frame hf hi he hy))
    simpa only [Pay,v,ite_eq_left hy,ite_eq_left (inbox_next hy n)] using h
  · obtain ⟨h1,h2⟩ := ht x n hy hr.2.1 hb
    unfold Pay v
    rw [ite_eq_right hy]
    split
    next hc =>
      have := cv_nonpos (pos hr.1 n) hc.1
      omega
    next hc => have := h2 hc; omega

end Fl27

namespace Fl27
open Function Finset
def K (x i : ℕ) := ((range i).filter (fun j => X x j % 2 = 1)).card
def Fork (x y i j : ℕ) :=
      0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ X x i = X y j ∧ X x (i - 1) ≠ X y (j - 1)
def Fit (H B : ℕ) :=
      ∃ u : ℕ → ℕ, (∀ x : ℕ, 0 < x → x ≤ H → u x ≤ 2 * H) ∧
        (∀ x y i j : ℕ, Box H x i → Box H y j → Fork x y i j →
          |(K x i : ℤ) - (K y j : ℤ) - (u x : ℤ) + (u y : ℤ)| ≤ (B : ℤ))
def Branch (H x : ℕ) := ((Icc 1 H).filter (fun z => T z = x)).card ≥ 2
instance (H x : ℕ) : Decidable (Branch H x) := by unfold Branch; infer_instance
def sites (H x i : ℕ) := (range i).filter fun j => Branch H (X x j)
def r (H x p : ℕ) := (sites H x p).card
def Rate (H B : ℕ) := ∀ x p, Prim x p → Box H x (p-1) →
      0 < r H x p → K x p ≤ B + K x p / r H x p
def Valid (H B : ℕ) (v : ℕ → ℕ) :=
   ∀ x n, InBox H x → 0 < x → S x n → Branch H (X x n) →
     v x ≤ K x n + v (X x n) ∧ K x n + v (X x n) ≤ v x + B
def Extend (H : ℕ) (v u : ℕ → ℕ) :=
   (∀ x, 0 < x → x ≤ H → u x ≤ 2 * H) ∧
   (∀ x, 0 < x → InBox H x → u x = v x) ∧
   (∀ x, 0 < x → x ≤ H → T x ≤ H → ¬ InBox H x → u x = K x 1 + u (T x))
end Fl27

namespace Fl27
open Finset
@[simp] lemma Kzero (x : ℕ) : K x 0 = 0 := by simp [K]
lemma Kone (x : ℕ) : K x 1 = if x % 2 = 1 then 1 else 0 := by
  unfold K
  rw [show range 1 = insert 0 (∅ : Finset ℕ) by decide,filter_insert,filter_empty,zero]
  split <;> simp
lemma Kle (x n : ℕ) : K x n ≤ n := (card_filter_le _ _).trans (card_range n).le
lemma Ksucc (x i : ℕ) : K x (i+1) = K x i + K (X x i) 1 := by
  rw [Kone]
  unfold K
  rw [range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp
lemma Kadd (x i j : ℕ) : K x (i+j) = K x i + K (X x i) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,Ksucc,ih,add,Ksucc _ j,Nat.add_assoc]
end Fl27

namespace Fl27
open Finset
variable {H x p i j z y B : ℕ}

def fnOut (H x p i z : ℕ) : Prop :=
  1 ≤ z ∧ z ≤ H ∧ X z 1 = X x i ∧ X z p ≠ z

lemma fnOutside (hx : Prim x p) (hi : i ∈ sites H x p) :
    ∃ z, fnOut H x p i z := by
  have hp := hx.2.1
  let A := (Icc 1 H).filter (fun a => T a = X x i)
  have hcard : 2 ≤ A.card := (mem_filter.mp hi).2
  by_contra hn
  have sub : A ⊆ {X (X x i) (p-1)} := by
    intro a ha
    obtain ⟨hb,ht⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    have hc : X a p = a := by
      by_contra h
      exact hn ⟨a,hl,hu,ht,h⟩
    rw [mem_singleton, ← ht]
    change a = X (X a 1) (p-1)
    rw [← add, show 1+(p-1) = p by omega,hc]
  have h := card_le_card sub
  rw [card_singleton] at h
  omega

lemma fnOrbit (ha : fnOut H x p i z) (n : ℕ) :
    X z (1+n) = X x (i+n) := by
  rw [add,ha.2.2.1,add]

lemma fnSegment (hx : Prim x p) (hb : Box H x (p-1))
    (ha : fnOut H x p i z) {n : ℕ} (hn : n < p) :
    Box H z (1+n) ∧ S z (1+n) := by
  have hp := hx.2.1
  have hc := hx.2.2.1
  have hnz (t : ℕ) : X z (t+1) ≠ z := by
    rw [Nat.add_comm,fnOrbit ha]
    intro he
    exact ha.2.2.2 (by rw [← he,shiftret hc])
  refine ⟨⟨ha.1,?_⟩,?_⟩
  · intro t _
    cases t with
    | zero => exact ha.2.1
    | succ t =>
      rw [Nat.add_comm,fnOrbit ha,← reduce hc]
      exact hb.2 _ (Nat.le_sub_one_of_lt (Nat.mod_lt _ hp))
  · intro a ha' b hb' hab
    change a ≤ 1+n at ha'
    change b ≤ 1+n at hb'
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => exact (hnz b hab.symm).elim
    | succ a =>
      cases b with
      | zero => exact (hnz a hab).elim
      | succ b =>
        have ht (t : ℕ) : X (X z (t+1)) (p - i % p) = X x t := by
          rw [Nat.add_comm,fnOrbit ha, add x i, ← reduce hc i, ← add, ← add]
          rw [show i % p + (t + (p-i % p)) = p+t by have := Nat.mod_lt i hp; omega,
            add,hc]
        have h := congrArg (fun a => X a (p-i % p)) hab
        change X (X z (a+1)) (p-i % p) = X (X z (b+1)) (p-i % p) at h
        rw [ht,ht] at h
        exact congrArg Nat.succ (hx.2.2.2 (show a ≤ p-1 by omega)
          (show b ≤ p-1 by omega) h)
def fnFits (H B : ℕ) (u : ℕ → ℕ) := ∀ x y i j : ℕ, Box H x i → Box H y j →
    Fork x y i j →
      |(K x i : ℤ) - (K y j : ℤ) - (u x : ℤ) + (u y : ℤ)| ≤ (B : ℤ)

def fnW (x : ℕ) (u : ℕ → ℕ) (i z : ℕ) : ℤ := (u z : ℤ) - K z 1 + K x i

lemma fnCost {u : ℕ → ℕ} (h : fnFits H B u) (hx : Prim x p)
    (hb : Box H x (p-1)) (ha : fnOut H x p i z) (hd : fnOut H x p j y)
    {n : ℕ} (hn : n < p) (hn' : 0 < n) (he : X x (i+n) = X x j) :
    fnW x u j y - fnW x u i z + K x (i+n) - K x j ≤ (B : ℤ) := by
  obtain ⟨hzb,hzs⟩ := fnSegment hx hb ha hn
  obtain ⟨hyb,hys⟩ := fnSegment hx hb hd hx.2.1
  have hf : Fork z y (1+n) 1 := by
    refine ⟨by omega,by omega,hzs,hys,?_,?_⟩
    · rw [fnOrbit ha,he,hd.2.2.1]
    · rw [show 1+n-1 = 1+(n-1) by omega,fnOrbit ha]
      intro hq
      change X x (i+(n-1)) = y at hq
      exact hd.2.2.2 (by rw [← hq,shiftret hx.2.2.1])
  have hh := (abs_le.mp (h z y (1+n) 1 hzb hyb hf)).2
  rw [Kadd,ha.2.2.1] at hh
  unfold fnW
  rw [Kadd x i]
  omega

lemma fnSpread (A : Finset ℕ) (w : ℕ → ℤ) (t : ℤ) (ha : A.Nonempty)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i < j → t ≤ w j - w i) :
    ∃ i ∈ A, ∃ j ∈ A, i ≤ j ∧ (A.card : ℤ)*t ≤ w j - w i + t := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let i := A.min' ha
    have hi : i ∈ A := min'_mem _ _
    by_cases hn : (A.erase i).Nonempty
    · obtain ⟨a,ha',b,hb',hab,hc⟩ := ih _ (erase_ssubset hi) hn
        (fun x hx y hy => hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
      have hia : i < a :=
        lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase ha')) (ne_of_mem_erase ha').symm
      have hw := hs i hi a (mem_of_mem_erase ha') hia
      refine ⟨i,hi,b,mem_of_mem_erase hb',by omega,?_⟩
      rw [← card_erase_add_one hi, Nat.cast_add, Nat.cast_one,add_mul, one_mul]
      omega
    · have hc := card_erase_add_one hi
      rw [not_nonempty_iff_eq_empty.mp hn,card_empty,zero_add] at hc
      exact ⟨i,hi,i,hi,le_rfl,by simp [← hc]⟩

lemma fk_nec {H B : ℕ} (h : Fit H B) : Rate H B := by
  obtain ⟨u,_,hu⟩ := h
  intro x p hx hb hr
  let A := sites H x p
  have ha : A.Nonempty := card_pos.mp hr
  have hop : ∀ i, ∃ z, i ∈ A → fnOut H x p i z := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨z,hz⟩ := fnOutside hx hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun a => (hi a).elim⟩
  choose z hz using hop
  let w := fun i => fnW x u i (z i)
  have hl : ∀ i ∈ A, ∀ j ∈ A, i < j →
      (K x p : ℤ) - B ≤ w j - w i ∧ w j - w i ≤ B := by
    intro i hi j hj hij
    have hjp := mem_range.mp (mem_filter.mp hj).1
    have e1 : i + (j-i) = j := by omega
    have e2 : j + (p+i-j) = p+i := by omega
    have h1 := fnCost (n := j-i) hu hx hb (hz i hi) (hz j hj) (by omega)
      (by omega) (by rw [e1])
    have h2 := fnCost (n := p+i-j) hu hx hb (hz j hj) (hz i hi) (by omega)
      (by omega) (by rw [e2,add,hx.2.2.1])
    rw [e1] at h1
    rw [e2,Kadd x p,hx.2.2.1] at h2
    unfold w
    omega
  obtain ⟨i,hi,j,hj,hij,hc⟩ := fnSpread A w ((K x p : ℤ) - B) ha
    (fun i hi j hj hij => (hl i hi j hj hij).1)
  have hw : w j - w i ≤ (B : ℤ) := by
    rcases hij.eq_or_lt with h'|h'
    · rw [h']; omega
    · exact (hl i hi j hj h').2
  by_cases he : K x p ≤ B
  · exact he.trans (Nat.le_add_right _ _)
  have ht : ((A.card : ℤ)*((K x p : ℤ)-B)) ≤ (K x p : ℤ) := by omega
  have ht' : A.card * (K x p - B) ≤ K x p := by
    rw [← Nat.cast_sub (lt_of_not_ge he).le] at ht
    exact_mod_cast ht
  rw [Nat.mul_comm] at ht'
  have hd : K x p - B ≤ K x p / r H x p := (Nat.le_div_iff_mul_le hr).mpr ht'
  omega
end Fl27

namespace Fl27
open Finset Function

private lemma feBound {H x n : ℕ} (hs : S x n) (hb : Box H x n) : n+1 ≤ H := by
  have h : (range (n+1)).card ≤ (Icc 1 H).card := by
    apply card_le_card_of_injOn (X x)
    · intro i hi
      exact mem_Icc.mpr ⟨pos hb.1 _, hb.2 i (Nat.le_of_lt_succ (mem_range.mp hi))⟩
    · intro i hi j hj e
      exact hs (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp hi))
        (show j ≤ n from Nat.le_of_lt_succ (mem_range.mp hj)) e
  simpa using h

private lemma feAppend {H x n : ℕ} (hx : 0 < x) (hH : x ≤ H)
    (hc : ¬ InBox H x) (hs : S (T x) n) (hb : Box H (T x) n) :
    S x (n+1) ∧ Box H x (n+1) := by
  have eq (i : ℕ) : X x (i+1) = X (T x) i := by
    rw [Nat.add_comm, add]
    rfl
  have bb : Box H x (n+1) := by
    refine ⟨hx, ?_⟩
    rintro (_|i) hi
    · exact hH
    · rw [eq]
      exact hb.2 i (by omega)
  have ne (i : ℕ) (hi : i+1 ≤ n+1) (he : X x (i+1) = x) : False := by
    apply hc
    refine ⟨⟨_, Nat.succ_pos _, he⟩, fun t => ?_⟩
    rw [← reduce he t]
    exact bb.2 _ ((Nat.mod_lt t (Nat.succ_pos i)).le.trans hi)
  refine ⟨?_, bb⟩
  rintro (_|i) hi (_|j) hj he
  · rfl
  · exact (ne j hj he.symm).elim
  · exact (ne i hi he).elim
  · rw [eq, eq] at he
    exact congrArg Nat.succ (hs (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) he)

lemma fk_ext {H : ℕ} (v : ℕ → ℕ)
    (hv : ∀ x p, Prim x p → InBox H x → v x ≤ 2*p) : ∃ u, Extend H v u := by
  classical
  let f : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun x => if InBox H x then v x else 0)
    (fun _ u x => if InBox H x then v x else if T x ≤ H then K x 1 + u (T x) else 0)
  have fc (N x : ℕ) (h : InBox H x) : f N x = v x := by
    cases N <;> simp [f,h]
  have fn (N x : ℕ) (h : ¬ InBox H x) :
      f (N+1) x = if T x ≤ H then K x 1 + f N (T x) else 0 := by
    simp [f,h]
  have aux (N x : ℕ) (hx : 0 < x) (hH : x ≤ H) :
      ∃ n, S x n ∧ Box H x n ∧ f N x ≤ 2*(n+1) ∧
        (n < N → f (N+1) x = f N x) := by
    induction N generalizing x with
    | zero =>
      by_cases hc : InBox H x
      · have h := baseprim hx hc.1
        refine ⟨_, h.2.2.2, ⟨hx,fun i _ => hc.2 i⟩, ?_, by omega⟩
        rw [fc _ _ hc]
        have := hv x _ h hc
        omega
      refine ⟨0, ?_, ?_, by simp [f,hc], by omega⟩
      · intro i hi j hj _
        change i ≤ 0 at hi
        change j ≤ 0 at hj
        omega
      · refine ⟨hx,fun i hi => ?_⟩
        rwa [show i = 0 by omega, zero]
    | succ N ih =>
      obtain ⟨n,hs,hb,hh,_⟩ := ih x hx hH
      by_cases hc : InBox H x
      · refine ⟨n, hs, hb, ?_, fun _ => ?_⟩
        · exact (fc (N+1) x hc).le.trans ((fc N x hc).symm.le.trans hh)
        · exact (fc (N+1+1) x hc).trans (fc (N+1) x hc).symm
      by_cases he : T x ≤ H
      · obtain ⟨m,gs,gb,gh,ge⟩ := ih (T x) (pos hx 1) he
        obtain ⟨js,jb⟩ := feAppend hx hH hc gs gb
        refine ⟨m+1, js, jb, ?_, fun lt => ?_⟩
        · rw [fn _ _ hc, ite_eq_left he]
          have := Kle x 1
          omega
        · exact (fn (N+1) x hc).trans ((by rw [ge (by omega)] :
            (if T x ≤ H then K x 1 + f (N+1) (T x) else 0) =
            (if T x ≤ H then K x 1 + f N (T x) else 0)).trans (fn N x hc).symm)
      · refine ⟨n, hs, hb, ?_, fun _ => ?_⟩
        · rw [fn _ _ hc, ite_eq_right he]
          omega
        · exact ((fn (N+1) x hc).trans (ite_eq_right he)).trans
            ((fn N x hc).trans (ite_eq_right he)).symm
  refine ⟨f H, ?_, fun x _ h => fc H x h, ?_⟩
  · intro x hx hH
    obtain ⟨n,hs,hb,hh,_⟩ := aux H x hx hH
    have := feBound hs hb
    omega
  · intro x hx hH ht hc
    obtain ⟨n,hs,hb,_,he⟩ := aux H x hx hH
    have := feBound hs hb
    exact (he (by omega)).symm.trans ((fn H x hc).trans (ite_eq_left ht))

end Fl27

namespace Fl27
open Finset

private lemma ff_branch {H x y i j : ℕ}
    (hx : Box H x i) (hy : Box H y j) (hf : Fork x y i j) :
    Branch H (X x i) := by
  obtain ⟨hi,hj,_,_,hxy,hne⟩ := hf
  have hsub : ({X x (i-1), X y (j-1)} : Finset ℕ) ⊆
      (Icc 1 H).filter (fun z => T z = X x i) := by
    intro z hz
    rcases mem_insert.mp hz with h | h
    · subst z
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos hx.1 _, hx.2 _ (by omega)⟩, ?_⟩
      rw [← succ, Nat.sub_add_cancel hi]
    · have hz' := mem_singleton.mp h
      subst z
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos hy.1 _, hy.2 _ (by omega)⟩, ?_⟩
      rw [← succ, Nat.sub_add_cancel hj, hxy]
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simpa using hne), card_singleton] at hcard
  exact hcard

/-- The error on each incoming path belongs to the same interval of length B. -/
private lemma ff_path {H B : ℕ} {v u : ℕ → ℕ} (hv : Valid H B v) (hu : Extend H v u)
    (x n : ℕ) (hx : Box H x n) (hs : S x n) (hb : Branch H (X x n)) :
    u x ≤ K x n + u (X x n) ∧ K x n + u (X x n) ≤ u x + B := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    by_cases hc : InBox H x
    · rw [hu.2.1 x hx.1 hc, hu.2.1 _ (pos hx.1 _) (inbox_next hc _)]
      exact hv x _ hc hx.1 hs hb
    have hbox : Box H (X x 1) n := by
      refine ⟨pos hx.1 _, fun i hi => ?_⟩
      rw [← add]
      exact hx.2 _ (by omega)
    have hinj : S (X x 1) n := by
      intro i hi j hj he
      change i ≤ n at hi
      change j ≤ n at hj
      rw [← add, ← add] at he
      exact Nat.add_left_cancel (hs (show 1+i ≤ n+1 by omega) (show 1+j ≤ n+1 by omega) he)
    have he : u x = K x 1 + u (X x 1) :=
      hu.2.2 x hx.1 (hx.2 0 (by omega)) (hx.2 1 (by omega)) hc
    rw [Nat.add_comm n 1, add] at hb
    have hp := ih _ hbox hinj hb
    rw [Nat.add_comm n 1, Kadd, add, he]
    omega

lemma fk_fit {H B : ℕ} {v u : ℕ → ℕ} (hv : Valid H B v) (hu : Extend H v u) : Fit H B := by
  refine ⟨u, hu.1, ?_⟩
  intro x y i j hx hy hf
  have hb := ff_branch hx hy hf
  obtain ⟨_,_,hs,ht,he,_⟩ := hf
  have ha := ff_path hv hu x i hx hs hb
  rw [he] at hb ha
  have hd := ff_path hv hu y j hy ht hb
  rw [abs_le]
  omega

end Fl27


namespace Fl27
open Function Finset
variable {x m H B n p i j : ℕ}

def fare (H m p i : ℕ) := K m p + r H m i * (K m p / r H m p) - K m i
def FKVal (H x a : ℕ) := ∃ m p i, Frame m p ∧ i < p ∧ X m i = x ∧ a = fare H m p i
noncomputable def fv (H x : ℕ) : ℕ := by
  classical
  exact if h : ∃ a, FKVal H x a then h.choose else 0

lemma fv_eq (h : Frame m p) (hi : i < p) (H : ℕ) :
    fv H (X m i) = fare H m p i := by
  have hw : ∃ a, FKVal H (X m i) a := ⟨_,m,p,i,h,hi,rfl,rfl⟩
  unfold fv
  rw [dite_eq_left hw]
  obtain ⟨y,q,j,hq,hj,he,hz⟩ := hw.choose_spec
  have h₁ := h.2 (i+(q-j))
  rw [add,frame_reach hq hj he] at h₁
  have h₂ := hq.2 (j+(p-i))
  rw [add,frame_reach h hi he.symm] at h₂
  have ym := Nat.le_antisymm h₂ h₁
  subst y
  have ep := prim_uniq hq.1 h.1
  subst q
  have ji := h.1.2.2.2 (show j ≤ p-1 by omega) (show i ≤ p-1 by omega) he
  subst j
  exact hz

lemma ri_mono (h : i ≤ j) (H m : ℕ) : r H m i ≤ r H m j :=
  card_le_card (filter_subset_filter _ (range_mono h))

lemma ri_lt (h : i < j) (hb : Branch H (X m i)) : r H m i < r H m j := by
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono h.le),?_⟩
  intro e
  have hi := e (show i ∈ sites H m j from mem_filter.mpr ⟨mem_range.mpr h,hb⟩)
  exact (lt_irrefl i) (mem_range.mp (mem_filter.mp hi).1)

lemma fk_cap (H m : ℕ) (hi : i ≤ p) : r H m i * (K m p / r H m p) ≤ K m p :=
  (Nat.mul_le_mul_right _ (ri_mono hi H m)).trans (Nat.mul_div_le _ _)

lemma fv_bound (H : ℕ) (hx : Prim x p) : fv H x ≤ 2*p := by
  obtain ⟨m,q,i,h,hi,he⟩ := frame_exists hx.1 ⟨p,hx.2.1,hx.2.2.1⟩
  have eq := shiftret hx.2.2.1 (q-i)
  rw [frame_reach h hi he] at eq
  have ht : q ≤ p := by
    by_contra! hlt
    have t := h.1.2.2.2 (show p ≤ q-1 by omega) (show 0 ≤ q-1 by omega) eq
    exact hx.2.1.ne t.symm
  rw [← he,fv_eq h hi]
  unfold fare
  have := fk_cap H m hi.le
  have := Kle m q
  omega

lemma fk_eqn (hi : i ≤ p) (H m : ℕ) :
    fare H m p i + K m i = K m p + r H m i * (K m p / r H m p) := by
  have h := Kadd m i (p-i)
  rw [Nat.add_sub_of_le hi] at h
  exact Nat.sub_add_cancel (by omega)

lemma fk_valid (rate : Rate H B) : Valid H B (fv H) := by
  intro x n hc hx hs hb
  obtain ⟨m,p,i,h,hi,he⟩ := frame_exists hx hc.1
  have hp := h.1.2.1
  have hrate := rate m p h.1 (on_frame h hi he hc)
  subst x
  have hn : n < p := by
    by_contra! hle
    have e := hs (show p ≤ n by omega) (show 0 ≤ n by omega) (shiftret h.1.2.2.1 i)
    omega
  rw [← add] at hb
  rw [← add, fv_eq h hi]
  have a := Kadd m i n
  have c := fk_cap H m hi.le
  have z := fk_eqn hi.le H m
  by_cases hlt : i+n < p
  · rw [fv_eq h hlt]
    have l := ri_lt hlt hb
    have he := hrate (by omega)
    have hf := fk_eqn hlt.le H m
    have hlo := Nat.mul_le_mul_right (K m p / r H m p)
      (ri_mono (show i ≤ i+n by omega) H m)
    have hhi := Nat.mul_le_mul_right (K m p / r H m p) l
    rw [Nat.succ_mul] at hhi
    have hc' := fk_cap H m (le_refl p)
    omega
  · let j := i+n-p
    have hj : j < i := by unfold j; omega
    have hjp := hj.trans hi
    have eq : i+n = p+j := by unfold j; omega
    have ht : X m (i+n) = X m j := by rw [eq, add,h.1.2.2.1]
    rw [ht] at hb
    rw [ht, fv_eq h hjp]
    rw [eq,Kadd,h.1.2.2.1] at a
    have l := ri_lt hj hb
    have he := hrate (by have := ri_mono hi.le H m; omega)
    have hf := fk_eqn hjp.le H m
    have hlo := Nat.mul_le_mul_right (K m p / r H m p) l
    rw [Nat.succ_mul] at hlo
    omega

end Fl27

namespace Fl27
theorem fk_main : ∀ H B : ℕ, Fit H B ↔ Rate H B := by
  intro H B
  constructor
  · exact Fl27.fk_nec
  · intro h
    obtain ⟨u,hu⟩ := Fl27.fk_ext (H := H) (Fl27.fv H) (fun _ _ hp _ => Fl27.fv_bound H hp)
    exact Fl27.fk_fit (Fl27.fk_valid h) hu
end Fl27

namespace Fl27
open Function

lemma period_affine (x n : ℕ) :
    ∃ d c : ℕ, 2^n * X x n = (2*d+1) * x + c ∧ c ≤ 4^n := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨d,c,he,hc⟩ := ih
    rw [succ, pow_succ, pow_succ, mul_assoc]
    unfold T
    split
    · next h =>
      refine ⟨d,c,?_,by omega⟩
      rw [show 2 * (X x n / 2) = X x n by omega,he]
    · next h =>
      have hp : (2:ℕ)^n ≤ 4^n := Nat.pow_le_pow_left (by decide) _
      refine ⟨3*d+1,3*c+2^n,?_,by omega⟩
      rw [show 2 * ((3 * X x n + 1) / 2) = 3 * X x n + 1 by omega]
      calc
        _ = 3 * (2^n * X x n) + 2^n := by ring
        _ = _ := by rw [he]; ring

lemma period_bound (B : ℕ) (hc : ∀ x p, Prim x p → p ≤ B) :
    ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M := by
  refine ⟨4^B,?_⟩
  intro x p hx hp he
  have h := baseprim hx ⟨p,hp,he⟩
  generalize minimalPeriod T x = n at h
  have hn := hc x n h
  obtain ⟨d,c,ha,hu⟩ := period_affine x n
  rw [h.2.2.1] at ha
  have hle : 2*d+1 ≤ 2^n := by
    exact Nat.le_of_mul_le_mul_right (ha ▸ Nat.le_add_right _ c) hx
  have hl : 2*d+1 < 2^n := by
    have hpos := h.2.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [pow_succ] at hle ⊢
    omega
  have hh := Nat.mul_le_mul_right x hl
  rw [ha, Nat.succ_mul] at hh
  exact le_trans (show x ≤ c by omega) (hu.trans (Nat.pow_le_pow_right (by decide) hn))
end Fl27

namespace Fl27

lemma odd_cost_power (x n : ℕ) : 2 ^ n * X x n ≤ 4 ^ K x n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : 2 * T (X x n) ≤ 4 ^ K (X x n) 1 * X x n := by
      rw [Kone]
      unfold T
      split <;> split <;> norm_num <;> omega
    rw [succ, pow_succ, mul_assoc, Ksucc, pow_add]
    calc
      _ ≤ 2 ^ n * (4 ^ K (X x n) 1 * X x n) := Nat.mul_le_mul_left _ hs
      _ = 4 ^ K (X x n) 1 * (2 ^ n * X x n) := by ring
      _ ≤ 4 ^ K (X x n) 1 * (4 ^ K x n * x) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma odd_period {x p : ℕ} (h : Prim x p) : p ≤ 2 * K x p := by
  have hh := odd_cost_power x p
  rw [h.2.2.1] at hh
  have hp := Nat.le_of_mul_le_mul_right hh h.1
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul] at hp
  exact le_of_not_gt (fun he => (Nat.pow_lt_pow_right (by decide : 1 < 2) he).not_ge hp)

lemma odd_bound (B : ℕ) (hc : ∀ x p, Prim x p → K x p ≤ B) :
    ∃ M : ℕ, ∀ x p, 0 < x → 0 < p → X x p = x → x ≤ M := by
  apply period_bound (2*B)
  intro x p h
  exact (odd_period h).trans (Nat.mul_le_mul_left _ (hc x p h))

end Fl27

namespace Fl27
open Finset

private lemma fm_branch {H y : ℕ} (hy : 2*y ≤ H) : Branch H y ↔ y % 3 = 2 := by
  unfold Branch
  constructor
  · intro h
    by_contra hn
    have hs : ((Icc 1 H).filter fun z => T z = y) ⊆ ({2*y} : Finset ℕ) := by
      intro z hz
      have he := (mem_filter.mp hz).2
      rw [mem_singleton]
      unfold T at he
      split at he <;> omega
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  · intro he
    have hs : ({2*y, (2*y-1)/3} : Finset ℕ) ⊆ ((Icc 1 H).filter fun z => T z = y) := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rw [mem_filter, mem_Icc]
      unfold T
      split <;> omega
    have hc := card_le_card hs
    rw [card_insert_of_notMem (by rw [mem_singleton]; omega), card_singleton] at hc
    exact hc

private lemma fm_append (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((range (n+1)).filter P).card = ((range n).filter P).card + if P n then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

private lemma fm_shift (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((range n).filter fun i => P (i+1)).card + (if P 0 then 1 else 0) =
      ((range n).filter P).card + (if P n then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fm_append, fm_append P]
    omega

private lemma fm_prev {x p : ℕ} (h : Prim x p) (i : ℕ) :
    ∃ j, T (X x j) = X x i := by
  have hp := h.2.1
  refine ⟨p+i-1, ?_⟩
  rw [← succ, Nat.sub_add_cancel (by omega), add, h.2.2.1]

private lemma fm_four {x p H : ℕ} (h : Prim x p) (hh : ∀ i, 2 * X x i ≤ H)
    (h8 : ∀ i, X x i % 8 ≠ 5) (i : ℕ) : X x i % 4 ≠ 0 := by
  intro hi
  have hl : ∀ t : ℕ, ∃ j, t < X x j ∧ X x j % 4 = 0 := by
    intro t
    induction t with
    | zero => exact ⟨i, pos h.1 i, hi⟩
    | succ t ih =>
      obtain ⟨j,hj,hj4⟩ := ih
      obtain ⟨k,hk⟩ := fm_prev h j
      have hk8 := h8 k
      refine ⟨k,?_⟩
      unfold T at hk
      split at hk <;> omega
  obtain ⟨k,hk,_⟩ := hl H
  have := hh k
  omega

lemma fork_mod {x p H : ℕ} (h : Prim x p) (hh : ∀ i, 2 * X x i ≤ H) :
    K x p ≤ r H x p ∧ (r H x p ≤ K x p ↔ ∀ i < p, X x i % 8 ≠ 5) := by
  let P := fun i => Branch H (X x i)
  let O := (range p).filter fun i => X x i % 2 = 1
  let Q := (range p).filter fun i => P (i+1)
  have hcard : Q.card = r H x p := by
    have he := fm_shift P p
    dsimp only [P] at he
    rw [h.2.2.1, zero] at he
    exact Nat.add_right_cancel he
  have hP : ∀ i, P (i+1) ↔ T (X x i) % 3 = 2 := by
    intro i
    dsimp only [P]
    rw [fm_branch (hh _), succ]
  have hsub : O ⊆ Q := by
    intro i hi
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,(hP i).mpr ?_⟩
    unfold T
    split <;> omega
  rw [← hcard]
  change O.card ≤ Q.card ∧ (Q.card ≤ O.card ↔ _)
  refine ⟨card_le_card hsub, ?_, ?_⟩
  · intro hc i _ hi
    have he : O = Q := eq_of_subset_of_card_le hsub hc
    have ha : ∀ j, T (X x j) % 3 = 2 → X x j % 2 = 1 := by
      intro j hj
      have eq := reduce h.2.2.1 j
      have hm : j % p ∈ Q := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h.2.1),
        (hP _).mpr (by rw [eq]; exact hj)⟩
      rw [← he] at hm
      rw [← eq]
      exact (mem_filter.mp hm).2
    specialize ha (i+1+1)
    rw [succ, succ] at ha
    unfold T at ha
    split_ifs at ha <;> omega
  · intro he
    have h8 : ∀ i, X x i % 8 ≠ 5 := by
      intro i
      rw [← reduce h.2.2.1 i]
      exact he _ (Nat.mod_lt _ h.2.1)
    apply card_le_card
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    have h3 := (hP i).mp hb
    obtain ⟨j,hj⟩ := fm_prev h i
    have h4 := fm_four h hh h8 j
    unfold T at h3 hj
    split at hj <;> split at h3 <;> omega

end Fl27


-- The previous finite characterization is included from my own ForkBoxPrice proof.
namespace Fl27
open Finset

lemma fbig {x p : ℕ} (hp : Prim x p) (L : ℕ) :
    ∃ H, L ≤ H ∧ ∀ i, 2 * X x i ≤ H := by
  refine ⟨max L ((range p).sup (fun j => 2 * X x j)), le_max_left _ _, ?_⟩
  intro i
  have := le_sup (s := range p) (f := fun j => 2 * X x j)
    (mem_range.mpr (Nat.mod_lt i hp.2.1))
  rw [reduce hp.2.2.1] at this
  exact this.trans (le_max_right _ _)

lemma branch_mono {H L x : ℕ} (h : L ≤ H) (hb : Branch L x) : Branch H x := by
  apply le_trans hb
  apply card_le_card
  exact filter_subset_filter _ (Icc_subset_Icc_right h)

lemma rmono {H L : ℕ} (h : L ≤ H) (x p : ℕ) : r L x p ≤ r H x p := by
  apply card_le_card
  intro i hi
  obtain ⟨hh,hb⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hh,branch_mono h hb⟩

theorem fork_criterion (B : ℕ) : (∀ H, Fit H B) ↔
    (∀ x p, Prim x p → K x p ≤ B ∨ (K x p = B + 1 ∧ ∀ i < p, X x i % 8 ≠ 5)) := by
  constructor
  · intro h x p hp
    obtain ⟨H,_,he⟩ := fbig hp 0
    obtain ⟨hle,heasy⟩ := fork_mod hp he
    by_cases hsmall : K x p ≤ B
    · exact Or.inl hsmall
    have hr : 0 < r H x p := by omega
    have hprice := (fk_main H B).mp (h H) x p hp
      ⟨hp.1,fun i _ => by have := he i; omega⟩ hr
    have hlo : 1 ≤ K x p / r H x p := by omega
    have hhi := (Nat.le_div_iff_mul_le hr).mp hlo
    rw [one_mul] at hhi
    rw [Nat.le_antisymm hhi hle,Nat.div_self (by omega)] at hprice
    exact Or.inr ⟨by omega,heasy.mp hhi⟩
  · intro h L
    apply (fk_main L B).mpr
    intro x p hp _ hr
    rcases h x p hp with hl|⟨he,hf⟩
    · exact hl.trans (Nat.le_add_right _ _)
    obtain ⟨H,hh,hb⟩ := fbig hp L
    have hc := (rmono hh x p).trans ((fork_mod hp hb).2.mpr hf)
    have hd : 1 ≤ K x p / r L x p :=
      (Nat.le_div_iff_mul_le hr).mpr (by simpa)
    omega

theorem fk_final :
    ((∀ B, ((∀ H, Fit H B) ↔
      (∀ x p, Prim x p → K x p ≤ B ∨ (K x p = B + 1 ∧ ∀ i < p, X x i % 8 ≠ 5)))) ∧
      ((∃ B, ∀ H, Fit H B) ↔ ∃ M : ℕ, ∀ x p, 0 < x → 0 < p → X x p = x → x ≤ M)) := by
  refine ⟨fork_criterion,?_,?_⟩
  · rintro ⟨B,hB⟩
    apply odd_bound (B+1)
    intro x p hp
    rcases (fork_criterion B).mp hB x p hp with h|⟨h,_⟩ <;> omega
  · rintro ⟨M,h⟩
    refine ⟨M,(fork_criterion M).mpr ?_⟩
    intro x p hp
    exact Or.inl ((Kle x p).trans
      (fit_len hp ⟨hp.1,fun i _ => h _ p (pos hp.1 i) hp.2.1 (shiftret hp.2.2.1 i)⟩))
end Fl27


theorem Conjectures.Collatz.ForkBinaryGap : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let K : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => X x i % 2 = 1)).card;
    let Box : ℕ → ℕ → ℕ → Prop := fun H x n => 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H);
    let Fork : ℕ → ℕ → ℕ → ℕ → Prop := fun x y i j =>
      0 < i ∧ 0 < j ∧ S x i ∧ S y j ∧ X x i = X y j ∧ X x (i - 1) ≠ X y (j - 1);
    let Fit : ℕ → ℕ → Prop := fun H B =>
      ∃ u : ℕ → ℕ, (∀ x : ℕ, 0 < x → x ≤ H → u x ≤ 2 * H) ∧
        (∀ x y i j : ℕ, Box H x i → Box H y j → Fork x y i j →
          |(K x i : ℤ) - (K y j : ℤ) - (u x : ℤ) + (u y : ℤ)| ≤ (B : ℤ));
    let Prim : ℕ → ℕ → Prop := fun x p => 0 < x ∧ 0 < p ∧ X x p = x ∧ S x (p - 1);
    let Easy : ℕ → ℕ → Prop := fun x p => ∀ i : ℕ, i < p → X x i % 8 ≠ 5;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    ((∀ B : ℕ, ((∀ H : ℕ, Fit H B) ↔
      (∀ x p : ℕ, Prim x p → K x p ≤ B ∨ (K x p = B + 1 ∧ Easy x p)))) ∧
      ((∃ B : ℕ, ∀ H : ℕ, Fit H B) ↔ F)))) := by
  exact Fl27.fk_final
