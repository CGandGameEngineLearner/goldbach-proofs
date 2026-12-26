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

def Inf (x : ℕ) := Function.Injective (X x)

/-- Two starts have a common future. -/
private def meet27 (x y : ℕ) := ∃ i j : ℕ, X x i = X y j

private lemma meet27_step (x n y : ℕ) :
    meet27 (X x n) y ↔ meet27 x y := by
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨n+i, j, (add x n i).trans h⟩
  · rintro ⟨i, j, h⟩
    refine ⟨i, j+n, ?_⟩
    rw [← add, Nat.add_comm n i, add x i n, h, add]

private lemma meet27_rep (x : ℕ) :
    ∃ r : ℕ, meet27 x r ∧ ∀ y, meet27 x y → r ≤ y := by
  classical
  have h : ∃ y, meet27 x y := ⟨x, 0, 0, rfl⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hy => Nat.find_min' h hy⟩

lemma escape : ∃ v : ℕ → ℤ, ∀ x, Inf x → ∀ n,
    Inf (X x n) ∧ 2 * (n : ℤ) + v (X x n) = v x := by
  classical
  choose r hr using meet27_rep
  have hmeet : ∀ x, ∃ i j, X x i = X (r x) j := fun x => (hr x).1
  choose i j hij using hmeet
  refine ⟨fun x => 2 * ((i x : ℤ) - (j x : ℤ)), ?_⟩
  intro x hx n
  constructor
  · intro a b hab
    rw [← add, ← add] at hab
    exact Nat.add_left_cancel (hx hab)
  · have er : r (X x n) = r x :=
      le_antisymm ((hr _).2 _ ((meet27_step x n _).mpr (hr x).1))
        ((hr x).2 _ ((meet27_step x n _).mp (hr _).1))
    have e : X x (i x + j (X x n)) = X x ((n + i (X x n)) + j x) := by
      rw [add x (i x), hij x, add x (n + i (X x n)), add x n, hij (X x n), er,
        ← add, ← add, Nat.add_comm (j x)]
    have he := hx e
    dsimp only
    omega

end Fl27


namespace Fl27

private lemma gtail_append {x n m : ℕ} (hc : ¬ Cyc (X x n)) (gs : S (X x n) m) :
    S x (n+m) := by
  have ne : ∀ i j : ℕ, i < j → j ≤ n+m → X x i ≠ X x j := by
    intro i j hij hj he
    by_cases hi : i ≤ n
    · have shift (k : ℕ) : X x (i + k) = X x (j + k) := by
        rw [add, add, he]
      apply hc
      refine ⟨j-i, by omega, ?_⟩
      rw [← add, show n+(j-i) = j+(n-i) by omega, ← shift, Nat.add_sub_of_le hi]
    have he' : X (X x n) (i-n) = X (X x n) (j-n) := by
      rwa [← add, ← add, Nat.add_sub_of_le (by omega : n ≤ i),
        Nat.add_sub_of_le (by omega : n ≤ j)]
    have eq := gs (Set.mem_Iic.mpr (by omega : i-n ≤ m))
      (Set.mem_Iic.mpr (by omega : j-n ≤ m)) he'
    omega
  intro i hi j hj he
  obtain h|h|h := lt_trichotomy i j
  · exact (ne i j h hj he).elim
  · exact h
  · exact (ne j i h hi he.symm).elim

lemma gt : ∃ u : ℕ → ℕ, ∀ x n, 0 < x → ¬ Cyc x →
    ¬ Function.Injective (X x) → S x n → n ≤ u x ∧
    (¬ Cyc (X x n) → n + u (X x n) ≤ u x) := by
  classical
  let u (x : ℕ) := if h : ∃ m : ℕ, ¬ S x m then Nat.find h - 1 else 0
  have sz (x : ℕ) : S x 0 := by
    intro i hi j hj _
    have := Set.mem_Iic.mp hi
    have := Set.mem_Iic.mp hj
    omega
  have su (x : ℕ) : S x (u x) := by
    unfold u
    split
    · rename_i h
      have hn : Nat.find h ≠ 0 := by
        intro e
        exact Nat.find_spec h (e.symm ▸ sz x)
      exact not_not.mp (Nat.find_min h (by omega : Nat.find h - 1 < Nat.find h))
    · exact sz x
  refine ⟨u, ?_⟩
  intro x n _ _ hni hs
  have h : ∃ m : ℕ, ¬ S x m := by
    by_contra he
    apply hni
    intro i j hij
    have hh : S x (max i j) := by
      by_contra h'
      exact he ⟨_, h'⟩
    exact hh (Set.mem_Iic.mpr (le_max_left _ _)) (Set.mem_Iic.mpr (le_max_right _ _)) hij
  have le (m : ℕ) (hm : S x m) : m ≤ u x := by
    have hh : ¬ Nat.find h ≤ m := by
      intro hle
      exact Nat.find_spec h (Set.InjOn.mono (Set.Iic_subset_Iic.mpr hle) hm)
    dsimp [u]
    rw [dite_eq_left h]
    omega
  exact ⟨le _ hs, fun hc => le _ (gtail_append hc (su _))⟩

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

-- Reuses my finite-window construction for Collatz.FloorBoxPrice.
namespace Fl27
open Function Finset

def Bdd (B : ℕ) := ∀ x p, Prim x p → p ≤ B

theorem all_small (B : ℕ) : (∀ H, Small H B) ↔ Bdd B := by
  constructor
  · intro hv x p hp
    let H := (range p).sup (X x)
    exact (small_iff H B).mp (hv H) x p hp ⟨hp.1, fun i hi =>
      le_sup (f := X x) (mem_range.mpr (show i < p by have := hp.2.1; omega))⟩
  · exact fun h H => (small_iff H B).mpr (fun x p hp _ => h x p hp)

lemma no_inf {x : ℕ} (hc : Cyc x) : ¬ Inf x := by
  rintro hf
  obtain ⟨p,hp,he⟩ := hc
  exact hp.ne (hf (show X x 0 = X x p from he.symm))

lemma inf_pre {x n : ℕ} (h : Inf (X x n)) : Inf x := by
  intro i j he
  have a : X (X x n) i = X (X x n) j := by
    rw [← add,← add,Nat.add_comm n i,Nat.add_comm n j,add,add,he]
  exact h a

theorem global_iff (B : ℕ) : Global B ↔ ∀ H, Small H B := by
  classical
  constructor
  · rintro ⟨v,hv⟩ H
    exact (small_iff H B).mpr (necessity (v := v) fun x n hr _ => hv x n hr)
  intro h
  have hB := (all_small B).mp h
  obtain ⟨u,hu⟩ := gt
  obtain ⟨v,hv⟩ := escape
  let label (x : ℕ) := if Inf x then v x else if Cyc x then cv x else 2 * (u x : ℤ)
  refine ⟨label,?_⟩
  intro x n hr
  by_cases hs : Inf x
  · obtain ⟨he,ht⟩ := hv x hs n
    simp only [Pay,label,ite_eq_left hs,ite_eq_left he,ht]
    omega
  have he : ¬ Inf (X x n) := fun h' => hs (inf_pre h')
  by_cases hc : Cyc x
  · obtain ⟨p,hp,hx⟩ := hc
    have hy : Cyc (X x n) := ⟨p,hp,shiftret hx n⟩
    have hpay := cv_pay hr.1 ⟨p,hp,hx⟩ hr (B := B) (fun m p _ hf _ _ => hB m p hf.1)
    simpa only [Pay,label,ite_eq_right hs,ite_eq_right he,ite_eq_left hy,
      ite_eq_left (show Cyc x from ⟨p,hp,hx⟩)] using hpay
  · obtain ⟨h1,h2⟩ := hu x n hr.1 hc hs hr.2.1
    simp only [Pay,label,ite_eq_right hs,ite_eq_right he,ite_eq_right hc]
    split
    next hy => have := cv_nonpos (pos hr.1 n) hy; omega
    next hy => have := h2 hy; omega

theorem global_result : (∀ B : ℕ, Global B ↔ ∀ H, Small H B) ∧
    ((∃ B, Global B) ↔ ∃ M : ℕ, ∀ x p, 0 < x → 0 < p → X x p = x → x ≤ M) := by
  refine ⟨global_iff,?_,?_⟩
  · rintro ⟨B,h⟩
    exact period_bound B ((all_small B).mp ((global_iff B).mp h))
  · rintro ⟨M,h⟩
    refine ⟨M,(global_iff M).mpr ((all_small M).mpr ?_)⟩
    intro x p hp
    exact fit_len hp ⟨hp.1,fun i _ => h _ p (pos hp.1 i) hp.2.1 (shiftret hp.2.2.1 i)⟩
end Fl27


theorem Conjectures.Collatz.FloorGlobalExtension : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let S : ℕ → ℕ → Prop := fun x n => Set.InjOn (X x) (Set.Iic n);
    let R : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ S x n ∧ max x (X x n) ≤ 4 * min x (X x n) ∧
      (∀ i : ℕ, i ≤ n → min x (X x n) ≤ X x i);
    let Pay : (ℕ → ℤ) → ℕ → ℕ → ℕ → Prop := fun v B x n =>
      2 * (n : ℤ) + v (X x n) ≤ v x + (B : ℤ);
    let Box : ℕ → ℕ → ℕ → Prop := fun H x n => 0 < x ∧ (∀ i : ℕ, i ≤ n → X x i ≤ H);
    let Small : ℕ → ℕ → Prop := fun H B =>
      ∃ v : ℕ → ℤ, (∀ u : ℕ, 0 < u → u ≤ H → |v u| ≤ 2 * (H : ℤ)) ∧
        (∀ x n : ℕ, R x n → Box H x n → Pay v B x n);
    let Global : ℕ → Prop := fun B => ∃ v : ℕ → ℤ, ∀ x n : ℕ, R x n → Pay v B x n;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    ((∀ B : ℕ, (Global B ↔ (∀ H : ℕ, Small H B))) ∧ ((∃ B : ℕ, Global B) ↔ F)))) := by
  exact Fl27.global_result
