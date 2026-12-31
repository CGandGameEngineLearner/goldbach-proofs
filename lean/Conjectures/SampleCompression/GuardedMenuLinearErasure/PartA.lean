import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

section
namespace ProperList
open Finset

variable {X : Type*} [LinearOrder X] {S T : Finset X} {x y z : X}

def pos (S : Finset X) (x : X) := (S.filter fun z => z < x).card

lemma pos_le (S : Finset X) (x : X) : pos S x ≤ S.card :=
  card_filter_le _ _

lemma pos_lt (hx : x ∈ S) : pos S x < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl x (mem_filter.mp (h hx)).2

lemma pos_strict (hx : x ∈ S) (lt : x < y) : pos S x < pos S y := by
  apply card_lt_card
  refine ⟨?_,fun h => ?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 lt⟩
  exact lt_irrefl x (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2

lemma pos_lt_iff (hx : x ∈ S) (hy : y ∈ S) : pos S x < pos S y ↔ x < y := by
  refine ⟨fun he => ?_,pos_strict hx⟩
  rcases lt_trichotomy x y with h|h|h
  · exact h
  · exact (ne_of_lt he (congrArg (pos S) h)).elim
  · exact (lt_asymm he (pos_strict hy h)).elim

lemma pos_inj (S : Finset X) : Set.InjOn (pos S) ↑S := by
  intro x hx y hy eq
  rcases lt_trichotomy x y with h|h|h
  · exact (ne_of_lt (pos_strict hx h) eq).elim
  · exact h
  · exact (ne_of_lt (pos_strict hy h) eq.symm).elim

lemma pos_range (S : Finset X) : S.image (pos S) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (pos_lt ha)
  · rw [card_image_of_injOn (pos_inj S), card_range]

lemma exists_pos {i : ℕ} (hi : i < S.card) : ∃ x ∈ S, pos S x = i := by
  have h := mem_range.mpr hi
  rw [← pos_range S] at h
  exact mem_image.mp h

lemma pos_mono (hs : T ⊆ S) (a : X) : pos T a ≤ pos S a :=
  card_le_card (filter_subset_filter _ hs)

lemma pos_image (hs : T ⊆ S) (hx : x ∈ S) :
    pos (T.image (pos S)) (pos S x) = pos T x := by
  have e : (T.image (pos S)).filter (· < pos S x) =
      (T.filter (· < x)).image (pos S) := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,lt⟩ := mem_filter.mp hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,(pos_lt_iff (hs ha) hx).mp lt⟩,rfl⟩
    · intro hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨ha,lt⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha,pos_strict (hs ha) lt⟩
  unfold pos at *
  rw [e]
  exact card_image_of_injOn ((pos_inj S).mono fun _ h => hs (mem_filter.mp h).1)

structure Next (S : Finset X) (x y : X) : Prop where
  left : x ∈ S
  right : y ∈ S
  index : pos S y = pos S x + 1

namespace Next

lemma lt (h : Next S x y) : x < y := (pos_lt_iff h.left h.right).mp (by
  rw [h.index]; exact Nat.lt_succ_self _)

lemma no_between (h : Next S x y) (hz : z ∈ S) (a : x < z) (b : z < y) : False := by
  have := pos_strict h.left a
  have := pos_strict hz b
  have := h.index
  omega

lemma left_eq (a : Next S x z) (b : Next S y z) : x = y := by
  exact pos_inj S a.left b.left (Nat.add_right_cancel (a.index.symm.trans b.index))

lemma right_eq (a : Next S x y) (b : Next S x z) : y = z :=
  pos_inj S a.right b.right (a.index.trans b.index.symm)

lemma restrict (h : Next S x y) (sub : T ⊆ S) (hx : x ∈ T) (hy : y ∈ T) :
    Next T x y := by
  have a := pos_strict hx h.lt
  refine ⟨hx,hy,?_⟩
  by_contra bad
  obtain ⟨z,hz,eq⟩ := exists_pos (show pos T x + 1 < T.card by
    have := pos_lt hy; omega)
  exact h.no_between (sub hz) ((pos_lt_iff hx hz).mp (by omega))
    ((pos_lt_iff hz hy).mp (by omega))

end Next

lemma prev_of_pos (hy : y ∈ S) (h : 0 < pos S y) : ∃ x, Next S x y := by
  obtain ⟨x,hx,eq⟩ := exists_pos (show pos S y - 1 < S.card by have := pos_lt hy; omega)
  exact ⟨x,hx,hy,by omega⟩

end ProperList
end

section
namespace ProperList
open Finset
variable {X : Type*} [LinearOrder X] {S P T : Finset X} {p c a : ℕ}

structure Kept (S P T : Finset X) (p c : ℕ) : Prop where
  sub : T ⊆ S
  hold : P ⊆ T
  first : ∀ x ∈ S, pos S x = 0 → x ∈ T
  same : ∀ x ∈ T, pos T x % p = pos S x % p
  gap : ∀ x y, Next S x y → x ∈ T → y ∉ T → pos T x % p = c

def chunk (T : Finset X) (a p : ℕ) : Finset X :=
  T.filter fun x => a ≤ pos T x ∧ pos T x < a + p

@[simp] lemma mem_chunk {x : X} :
    x ∈ chunk T a p ↔ x ∈ T ∧ a ≤ pos T x ∧ pos T x < a+p := mem_filter

lemma chunk_sub : chunk T a p ⊆ T := filter_subset _ _

lemma chunk_size (room : a+p ≤ T.card) : (chunk T a p).card = p := by
  have he : (chunk T a p).image (pos T) = (range p).image (a + ·) := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨_,h₁,h₂⟩ := mem_chunk.mp hx
      exact mem_image.mpr ⟨pos T x - a,mem_range.mpr (by omega),by omega⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have lt := mem_range.mp hj
      obtain ⟨x,hx,eq⟩ := exists_pos (show a + j < T.card by omega)
      exact mem_image.mpr ⟨x,mem_chunk.mpr ⟨hx,by omega,by omega⟩,eq⟩
  rw [← card_image_of_injOn ((pos_inj T).mono (show
    (↑(chunk T a p) : Set X) ⊆ T from fun _ h => chunk_sub h)),he,
    card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),card_range]

lemma chunk_residue (room : a+p ≤ T.card) {x : X} (hx : x ∈ T \ chunk T a p) :
    pos (T \ chunk T a p) x % p = pos T x % p := by
  obtain ⟨ht,hout⟩ := mem_sdiff.mp hx
  have outside : pos T x < a ∨ a+p ≤ pos T x := by
    by_contra bad
    exact hout (mem_chunk.mpr ⟨ht,by omega,by omega⟩)
  rcases outside with lt|ge
  · have eq : (T \ chunk T a p).filter (· < x) = T.filter (· < x) := by
      refine Subset.antisymm (filter_subset_filter _ sdiff_subset) ?_
      intro y hy
      obtain ⟨hy,ly⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,fun h => ?_⟩,ly⟩
      have := (mem_chunk.mp h).2.1
      have := pos_strict hy ly
      omega
    unfold pos
    rw [eq]
  · have hs : chunk T a p ⊆ T.filter (· < x) := by
      intro y hy
      obtain ⟨hy,_,lt⟩ := mem_chunk.mp hy
      exact mem_filter.mpr ⟨hy,(pos_lt_iff hy ht).mp (by omega)⟩
    have eq : (T \ chunk T a p).filter (· < x) =
        T.filter (· < x) \ chunk T a p := by
      ext y
      rw [mem_filter,mem_sdiff,mem_sdiff,mem_filter]
      exact and_right_comm
    have he := card_sdiff_add_card_eq_card hs
    rw [chunk_size room] at he
    unfold pos
    rw [eq,← he,Nat.add_mod_right]

lemma open_chunk (P T : Finset X) (hc : c < p) (room : (P.card+2)*p ≤ T.card) :
    ∃ a, 0 < a ∧ a+p ≤ T.card ∧ (a-1) % p = c ∧ Disjoint (chunk T a p) P := by
  let block (x : X) := (pos T x - (c+1)) / p
  have small : (P.image block).card < (range (P.card+1)).card := by
    rw [card_range]
    exact card_image_le.trans_lt (by omega)
  obtain ⟨i,hi,empty⟩ := exists_mem_notMem_of_card_lt_card small
  have ile : i ≤ P.card := by have := mem_range.mp hi; omega
  let a := c+1+i*p
  refine ⟨a,by unfold a; omega,?_,?_,disjoint_left.mpr ?_⟩
  · have h := Nat.mul_le_mul_right p ile
    rw [Nat.add_mul,Nat.two_mul] at room
    unfold a
    omega
  · have e : a-1 = c+i*p := by unfold a; omega
    rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
  · intro x hx hp
    obtain ⟨_,lo,up⟩ := mem_chunk.mp hx
    have eq : block x = i := by
      unfold block
      apply Nat.div_eq_of_lt_le
      · unfold a at lo
        omega
      · rw [Nat.succ_mul]
        unfold a at up
        omega
    exact empty (mem_image.mpr ⟨x,hp,eq⟩)

lemma Kept.shorten (h : Kept S P T p c) (hc : c < p)
    (room : (P.card+2)*p ≤ T.card) :
    ∃ U, Kept S P U p c ∧ U.card + p = T.card := by
  obtain ⟨a,ha,fit,rem,dis⟩ := open_chunk P T hc room
  let U := T \ chunk T a p
  have hu : U ⊆ T := sdiff_subset
  refine ⟨U,⟨hu.trans h.sub,?_,?_,?_,?_⟩,?_⟩
  · exact fun x hx => mem_sdiff.mpr ⟨h.hold hx,disjoint_left.mp dis.symm hx⟩
  · intro x hx eq
    have ht := h.first x hx eq
    have := pos_mono h.sub x
    exact mem_sdiff.mpr ⟨ht,fun hn => by have := (mem_chunk.mp hn).2.1; omega⟩
  · exact fun x hx => (chunk_residue fit hx).trans (h.same x (hu hx))
  · intro x y hn hx hy
    rw [show pos U x % p = _ from chunk_residue fit hx]
    by_cases hyt : y ∈ T
    · have he := (hn.restrict h.sub (hu hx) hyt).index
      have hyc : y ∈ chunk T a p := by
        by_contra no
        exact hy (mem_sdiff.mpr ⟨hyt,no⟩)
      obtain ⟨_,lo,up⟩ := mem_chunk.mp hyc
      have lt : pos T x < a := by
        by_contra no
        exact (mem_sdiff.mp hx).2 (mem_chunk.mpr ⟨hu hx,by omega,by omega⟩)
      rwa [show pos T x = a-1 by omega]
    · exact h.gap x y hn (hu hx) hyt
  · have eq := card_sdiff_add_card_eq_card (show chunk T a p ⊆ T from chunk_sub)
    rwa [chunk_size fit] at eq

end ProperList
end

section
namespace ProperList
open Finset
variable {X : Type*} [LinearOrder X] {S P T W : Finset X} {p c j : ℕ}

lemma Kept.shorten_many (h : Kept S P T p c) (hc : c < p)
    (j : ℕ) (room : (P.card+2+j)*p ≤ T.card) :
    ∃ U, Kept S P U p c ∧ U.card + j*p = T.card := by
  induction j generalizing T with
  | zero => exact ⟨T,h,by simp⟩
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.succ_mul] at room
    have lo : (P.card+2)*p ≤ T.card :=
      (Nat.mul_le_mul_right p (Nat.le_add_right _ j)).trans (by omega)
    obtain ⟨V,hv,ev⟩ := h.shorten hc lo
    obtain ⟨U,hu,eu⟩ := ih hv (by omega)
    exact ⟨U,hu,by rw [Nat.succ_mul]; omega⟩

lemma prescribe (hs : P ⊆ S) (hc : c < p)
    (room : (P.card+2+2*p)*p ≤ S.card) :
    ∃ U, Kept S P U p c ∧ U.card ≤ (P.card+2+2*p)*p ∧ U.card / p % p = c := by
  have hp : 0 < p := by omega
  let q := c + (P.card+2)/p * p + p
  have hmod : q % p = c := by
    unfold q
    rw [Nat.add_mod_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
  have hdiv := Nat.mod_add_div (P.card+2) p
  rw [Nat.mul_comm p] at hdiv
  have hrem := Nat.mod_lt (P.card+2) hp
  have qlo : P.card+2 ≤ q := by unfold q; omega
  have qhi : q+1 ≤ P.card+2+2*p := by unfold q; omega
  have large : q ≤ S.card / p := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_right p (by omega : q ≤ P.card+2+2*p)).trans room)
  let n := S.card / p - q
  have hfirst : Kept S P S p c :=
    ⟨Subset.rfl,hs,fun _ hx _ => hx,fun _ _ => rfl,fun _ _ hn _ h => (h hn.right).elim⟩
  have budget : (P.card+2+n)*p ≤ S.card :=
    (Nat.le_div_iff_mul_le hp).mp (by unfold n; omega)
  obtain ⟨U,hu,eq⟩ := hfirst.shorten_many hc n budget
  have size : U.card / p = q := by
    have he := congrArg (· / p) eq
    rw [Nat.add_mul_div_right _ _ hp] at he
    unfold n at he
    omega
  have lt := (Nat.div_lt_iff_lt_mul hp).mp (show U.card / p < q+1 by omega)
  exact ⟨U,hu,lt.le.trans (Nat.mul_le_mul_right p qhi),by rw [size,hmod]⟩

def allowed (U A : Finset X) (p : ℕ) : Prop :=
  ∀ x ∈ A, pos U x % p ≠ U.card / p % p

lemma keep_key (hs : P ⊆ S) (hw : W ⊆ P) (small : W.card < p)
    (room : (P.card+2+2*p)*p ≤ S.card) :
    ∃ U, Kept S P U p (U.card / p % p) ∧ U.card ≤ (P.card+2+2*p)*p ∧
      allowed U W p := by
  have miss : (W.image (fun x => pos S x % p)).card < (range p).card := by
    rw [card_range]
    exact card_image_le.trans_lt small
  obtain ⟨c,hc,no⟩ := exists_mem_notMem_of_card_lt_card miss
  obtain ⟨U,hu,cap,eq⟩ := prescribe hs (mem_range.mp hc) room
  refine ⟨U,eq.symm ▸ hu,cap,?_⟩
  intro x hx
  rw [hu.same x (hu.hold (hw hx)),eq]
  exact fun h => no (mem_image.mpr ⟨x,hx,h⟩)

end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

structure Problem (X H J : Type*) where
  test : H → X → Bool
  pick : Finset X → J → H

namespace Problem

variable {X H J : Type*} (D : Problem X H J) {k : ℕ} {S U W : Finset X}

def fits (S : Finset X) (h : H) := ∀ x ∈ S, D.test h x = true

def offer (S : Finset X) (k : ℕ) (h : H) :=
  ∃ A ⊆ S, A.card ≤ k ∧ ∃ j, D.pick A j = h

def ready (S : Finset X) (k : ℕ) := ∃ h, D.offer S k h ∧ D.fits S h

lemma offer_mono (hs : U ⊆ S) {h : H} (ho : D.offer U k h) : D.offer S k h := by
  obtain ⟨A,ha,size,j,eq⟩ := ho
  exact ⟨A,ha.trans hs,size,j,eq⟩

variable [LinearOrder X]

def sep (S : Finset X) (k : ℕ) (x y : X) : Prop :=
  ∃ A ⊆ S, A.card ≤ k ∧ x ∉ A ∧ y ∉ A ∧
    ∃ j, D.test (D.pick A j) x ≠ D.test (D.pick A j) y

def edges (S : Finset X) (k : ℕ) : Finset (X × X) := by
  classical
  exact (S ×ˢ S).filter fun e => Next S e.1 e.2 ∧ D.sep S k e.1 e.2

@[simp] lemma mem_edges {e : X × X} :
    e ∈ D.edges S k ↔ Next S e.1 e.2 ∧ D.sep S k e.1 e.2 := by
  classical
  rw [edges,mem_filter]
  exact ⟨And.right,fun a => ⟨mem_product.mpr ⟨a.1.left,a.1.right⟩,a⟩⟩

def preferred (U : Finset X) (k : ℕ) (h : H) : Prop :=
  D.fits U h ∧ ∃ A ⊆ U, A.card ≤ k ∧ allowed U A (k+1) ∧ ∃ j, D.pick A j = h

lemma preferred_offer {h : H} (a : D.preferred U k h) : D.offer U k h := by
  obtain ⟨_,A,ha,hsize,_,hj⟩ := a
  exact ⟨A,ha,hsize,hj⟩

theorem no_first_error {P : Finset X}
    (hold : (D.edges S k).image Prod.snd ⊆ P)
    (keep : Kept S P U (k+1) (U.card / (k+1) % (k+1)))
    {h : H} (hp : D.preferred U k h) : D.fits S h := by
  classical
  obtain ⟨fits,A,sub,size,allow,j,rfl⟩ := hp
  intro z hz
  by_contra bad
  let F := S.filter fun x => D.test (D.pick A j) x ≠ true
  have ne : F.Nonempty := ⟨z,mem_filter.mpr ⟨hz,bad⟩⟩
  let y := F.min' ne
  have hy : y ∈ F := F.min'_mem ne
  obtain ⟨ys,err⟩ := mem_filter.mp hy
  have yu : y ∉ U := fun h => err (fits y h)
  have yn : 0 < pos S y := Nat.pos_of_ne_zero (fun he => yu (keep.first y ys he))
  obtain ⟨x,hn⟩ := prev_of_pos ys yn
  have xa : x ∉ A := fun h => allow x h (keep.gap x y hn (sub h) yu)
  have correct : D.test (D.pick A j) x = true := by
    by_contra miss
    exact (not_le.mpr hn.lt) (F.min'_le x (mem_filter.mpr ⟨hn.left,miss⟩))
  have edge : (x,y) ∈ D.edges S k := by
    refine (D.mem_edges).mpr ⟨hn,A,sub.trans keep.sub,size,xa,fun h => yu (sub h),j,?_⟩
    exact fun eq => err (eq.symm.trans correct)
  exact yu (keep.hold (hold (mem_image.mpr ⟨(x,y),edge,rfl⟩)))

theorem short_message {cap : ℕ}
    (hw : W ⊆ S) (small : W.card ≤ k) (j : J) (ok : D.fits S (D.pick W j))
    (space : ((D.edges S k).card+k+2+2*(k+1))*(k+1) ≤ cap)
    (long : cap ≤ S.card) :
    ∃ U ⊆ S, U.card ≤ cap ∧ (∃ h, D.preferred U k h) ∧
      ∀ h, D.preferred U k h → D.fits S h := by
  let P := (D.edges S k).image Prod.snd ∪ W
  have subset : P ⊆ S := by
    apply union_subset _ hw
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ((D.mem_edges).mp he).1.right
  have upper : P.card ≤ (D.edges S k).card+k :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le small)
  have room : (P.card+2+2*(k+1))*(k+1) ≤ cap :=
    (Nat.mul_le_mul_right _ (by omega)).trans space
  obtain ⟨U,hu,le,live⟩ := keep_key subset (show W ⊆ P from subset_union_right)
    (show W.card < k+1 by omega) (room.trans long)
  refine ⟨U,hu.sub,le.trans room,?_,?_⟩
  · exact ⟨D.pick W j,fun x hx => ok x (hu.sub hx),W,
      subset_union_right.trans hu.hold,small,live,j,rfl⟩
  · exact fun _ h => D.no_first_error subset_union_left hu h

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset

variable {X : Type*} [DecidableEq X] {V : Finset X} {d m : ℕ}

omit [DecidableEq X] in
private lemma filter_count (V : Finset X) (p : X → Prop) [DecidablePred p] :
    (V.filter p).card = ∑ x ∈ V, if p x then 1 else 0 := by
  rw [← sum_filter p (fun _ => (1 : ℕ))]
  simp

lemma small_indegree (f : X → Finset X) (ne : V.Nonempty)
    (out : ∀ v ∈ V, (f v).card ≤ d) :
    ∃ v ∈ V, (V.filter fun x => v ∈ f x).card ≤ d := by
  by_contra! large
  have h := sum_lt_sum_of_nonempty ne large
  have b : ∑ v ∈ V, (V.filter fun x => v ∈ f x).card ≤ ∑ _v ∈ V, d := by
    simp only [filter_count]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [← filter_count]
    apply le_trans _ (out x hx)
    exact card_le_card fun _ hy => (mem_filter.mp hy).2
  exact (not_lt_of_ge b) h

theorem thin (f : X → Finset X) (out : ∀ v ∈ V, (f v).card ≤ d)
    (size : (2*d+1)*m ≤ V.card) :
    ∃ I ⊆ V, I.card = m ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → y ∉ f x := by
  induction m generalizing V with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨x,hx,indeg⟩ := small_indegree f (card_pos.mp (by omega)) out
    let Z := insert x (f x ∪ V.filter (fun y => x ∈ f y))
    have z : Z.card ≤ 2*d+1 := by
      apply (card_insert_le _ _).trans
      have := card_union_le (f x) (V.filter (fun y => x ∈ f y))
      have := out x hx
      omega
    have room : (2*d+1)*m ≤ (V \ Z).card :=
      le_trans (by omega : (2*d+1)*m ≤ V.card-Z.card) (le_card_sdiff _ _)
    obtain ⟨I,sub,hsize,good⟩ := ih (fun y hy => out y (mem_sdiff.mp hy).1) room
    have avoid (y : X) (hy : y ∈ I) : y ≠ x ∧ y ∉ f x ∧ x ∉ f y := by
      obtain ⟨hv,hz⟩ := mem_sdiff.mp (sub hy)
      simp only [Z,mem_insert,mem_union,mem_filter,hv,true_and,not_or] at hz
      exact hz
    have skip : x ∉ I := fun a => (avoid x a).1 rfl
    refine ⟨insert x I,insert_subset hx (sub.trans sdiff_subset),
      by rw [card_insert_of_notMem skip,hsize],?_⟩
    intro a ha b hb e
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb
    · exact (e rfl).elim
    · exact (avoid b hb).2.1
    · exact (avoid a ha').2.2
    · exact good a ha' b hb e

end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

variable {X H J : Type*} [LinearOrder X]
  {S W B : Finset X} {E I : Finset (X × X)} {k m n : ℕ}

structure Switches (S B : Finset X) (I : Finset (X × X)) : Prop where
  sub : B ⊆ S
  next : ∀ e ∈ I, Next S e.1 e.2
  left : ∀ e ∈ I, e.1 ∈ B
  right : ∀ e ∈ I, e.2 ∉ B

def fixedKey (B : Finset X) (I : Finset (X × X)) (A : Finset X) : Prop :=
  A ⊆ B ∧ ∀ e ∈ I, e.1 ∉ A

def touch (E : Finset (X × X)) (A : Finset X) :=
  E.filter fun e => e.1 ∈ A ∨ e.2 ∈ A

lemma touch_small (neigh : ∀ e ∈ E, Next S e.1 e.2) (A : Finset X) :
    (touch E A).card ≤ 2*A.card := by
  let L := E.filter fun e => e.1 ∈ A
  let R := E.filter fun e => e.2 ∈ A
  have l : L.card ≤ A.card := by
    refine card_le_card_of_injOn Prod.fst (fun _ h => (mem_filter.mp h).2) ?_
    intro e he f hf eq
    have h := neigh e (mem_filter.mp he).1
    rw [eq] at h
    exact Prod.ext eq (h.right_eq (neigh f (mem_filter.mp hf).1))
  have r : R.card ≤ A.card := by
    refine card_le_card_of_injOn Prod.snd (fun _ h => (mem_filter.mp h).2) ?_
    intro e he f hf eq
    have h := neigh e (mem_filter.mp he).1
    rw [eq] at h
    exact Prod.ext (h.left_eq (neigh f (mem_filter.mp hf).1)) eq
  have sub : touch E A ⊆ L ∪ R := by
    intro e he
    obtain ⟨h,ha⟩ := mem_filter.mp he
    exact mem_union.mpr (ha.imp (fun a => mem_filter.mpr ⟨h,a⟩)
      (fun b => mem_filter.mpr ⟨h,b⟩))
  exact (card_le_card sub).trans ((card_union_le L R).trans (by omega))

namespace Problem
variable (D : Problem X H J)

def reveals (B : Finset X) (I : Finset (X × X)) (k : ℕ) : Prop :=
  ∀ e ∈ I, ∃ A, fixedKey B I A ∧ A.card ≤ k ∧
    ∃ j, D.test (D.pick A j) e.1 ≠ D.test (D.pick A j) e.2

theorem separate (hw : W ⊆ S) (small : W.card ≤ k)
    (many : (4*k+9)*m + 2*k ≤ (D.edges S k).card)
    (space : k+(k+1)*m ≤ n) (room : n+m ≤ S.card) :
    ∃ B I, Switches S B I ∧ B.card = n ∧ I.card = m ∧
      fixedKey B I W ∧ D.reveals B I k := by
  classical
  let E := D.edges S k
  have ne (e) (he : e ∈ E) := ((D.mem_edges).mp he).1
  have ex (e : X × X) : ∃ A : Finset X, e ∈ E →
      A ⊆ S ∧ A.card ≤ k ∧ e.1 ∉ A ∧ e.2 ∉ A ∧
        ∃ j, D.test (D.pick A j) e.1 ≠ D.test (D.pick A j) e.2 := by
    by_cases h : e ∈ E
    · obtain ⟨A,hA⟩ := ((D.mem_edges).mp h).2
      exact ⟨A,fun _ => hA⟩
    · exact ⟨∅,fun q => (h q).elim⟩
  choose A ha using ex
  let V := E \ touch E W
  let F := fun e : X × X => touch E (insert e.1 (insert e.2 (A e)))
  have out (e) (he : e ∈ V) : (F e).card ≤ 2*k+4 := by
    apply (touch_small ne _).trans
    have := card_insert_le e.1 (insert e.2 (A e))
    have := card_insert_le e.2 (A e)
    have := (ha e (mem_sdiff.mp he).1).2.1
    omega
  have size : (2*(2*k+4)+1)*m ≤ V.card := by
    rw [show 2*(2*k+4)+1 = 4*k+9 by omega]
    have := touch_small ne W
    change (4*k+9)*m + 2*k ≤ E.card at many
    exact le_trans (by omega : (4*k+9)*m ≤ E.card-(touch E W).card) (le_card_sdiff _ _)
  obtain ⟨I,sub,ic,apart⟩ := thin F out size
  have inc (e) (he : e ∈ I) := (mem_sdiff.mp (sub he)).1
  have ns (e) (he : e ∈ I) := ne e (inc e he)
  have avoid (e) (he : e ∈ I) : e.1 ∉ W ∧ e.2 ∉ W :=
    not_or.mp (fun h => (mem_sdiff.mp (sub he)).2 (mem_filter.mpr ⟨inc e he,h⟩))
  have free (e) (he : e ∈ I) (f) (hf : f ∈ I) :
      f.1 ∉ A e ∧ f.2 ∉ A e ∧ f.2 ≠ e.1 := by
    by_cases eq : e = f
    · subst f
      exact ⟨(ha e (inc e he)).2.2.1,(ha e (inc e he)).2.2.2.1,(ns e he).lt.ne'⟩
    have p := apart e he f hf eq
    simp only [F,touch,mem_filter,inc f hf,true_and,mem_insert,not_or] at p
    exact ⟨p.1.2.2,p.2.2.2,p.2.1⟩
  let Z := I.image Prod.snd
  let L := W ∪ I.image Prod.fst ∪ I.biUnion A
  have hold : L ⊆ S \ Z := by
    intro x hx
    have ax : x ∈ S ∧ ∀ e ∈ I, e.2 ≠ x := by
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with a | a
        · exact ⟨hw a,fun e he eq => (avoid e he).2 (eq.symm ▸ a)⟩
        · obtain ⟨f,hf,rfl⟩ := mem_image.mp a
          exact ⟨(ns f hf).left,fun e he => (free f hf e he).2.2⟩
      obtain ⟨f,hf,mem⟩ := mem_biUnion.mp h
      exact ⟨(ha f (inc f hf)).1 mem,fun e he eq => (free f hf e he).2.1 (eq.symm ▸ mem)⟩
    exact mem_sdiff.mpr ⟨ax.1,fun h => by
      obtain ⟨e,he,eq⟩ := mem_image.mp h
      exact ax.2 e he eq⟩
  have cap : L.card ≤ n := by
    have bound := card_biUnion_le_card_mul I A k (fun e he => (ha e (inc e he)).2.1)
    have l : (I.image Prod.fst).card ≤ I.card := card_image_le
    have u := card_union_le W (I.image Prod.fst)
    apply (card_union_le _ _).trans
    rw [Nat.succ_mul,Nat.mul_comm k,← ic] at space
    omega
  have enough : n ≤ (S \ Z).card := by
    have z : Z.card ≤ I.card := card_image_le
    exact le_trans (by omega : n ≤ S.card-Z.card) (le_card_sdiff _ _)
  obtain ⟨B,hb,bs,bc⟩ := exists_subsuperset_card_eq hold cap enough
  refine ⟨B,I,⟨bs.trans sdiff_subset,ns,?_,?_⟩,bc,ic,⟨?_,fun e he => (avoid e he).1⟩,?_⟩
  · exact fun e he => hb (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he)))
  · exact fun e he a => (mem_sdiff.mp (bs a)).2 (mem_image_of_mem _ he)
  · exact fun _ hx => hb (mem_union_left _ (mem_union_left _ hx))
  · intro e he
    refine ⟨A e,⟨?_,fun f hf => (free e he f hf).1⟩,(ha e (inc e he)).2.1,
      (ha e (inc e he)).2.2.2.2⟩
    exact fun x hx => hb (mem_union_right _ (mem_biUnion.mpr ⟨e,he,hx⟩))

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

variable {X : Type*} [LinearOrder X] {S B : Finset X} {I : Finset (X × X)} {n : ℕ}

def row (B : Finset X) (size : B.card = n) (i : Fin n) : X :=
  (exists_pos (show i.val < B.card by rw [size]; exact i.isLt)).choose

lemma row_spec (size : B.card = n) (i : Fin n) :
    row B size i ∈ B ∧ pos B (row B size i) = i.val :=
  (exists_pos (show i.val < B.card by rw [size]; exact i.isLt)).choose_spec

def addr (size : B.card = n) (x : X) (hx : x ∈ B) : Fin n :=
  ⟨pos B x,by rw [← size]; exact pos_lt hx⟩

lemma row_addr (size : B.card = n) (x : X) (hx : x ∈ B) :
    row B size (addr size x hx) = x :=
  pos_inj B (row_spec size _).1 hx (row_spec size _).2

lemma addr_row (size : B.card = n) (i : Fin n) :
    addr size (row B size i) (row_spec size i).1 = i :=
  Fin.ext (row_spec size i).2

lemma row_image (size : B.card = n) {f : X → X} (inc : StrictMonoOn f ↑B) :
    ∃ h : (B.image f).card = n, ∀ i, row (B.image f) h i = f (row B size i) := by
  have h : (B.image f).card = n := (card_image_of_injOn inc.injOn).trans size
  refine ⟨h,fun i => ?_⟩
  let x := row B size i
  have hx : x ∈ B := (row_spec size i).1
  have eq : (B.image f).filter (· < f x) = (B.filter (· < x)).image f := by
    ext y
    constructor
    · intro hy
      obtain ⟨hz',lt⟩ := mem_filter.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,(inc.lt_iff_lt hz hx).mp lt⟩,rfl⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem _ h1,inc h1 hx h2⟩
  apply pos_inj (B.image f) (row_spec h i).1 (mem_image_of_mem f hx)
  rw [(row_spec h i).2,← (row_spec size i).2]
  unfold pos
  rw [eq,card_image_of_injOn (inc.injOn.mono fun _ hm => (mem_filter.mp hm).1)]

def jump (I : Finset (X × X)) (x : X) : X := by
  classical
  exact if h : ∃ y, (x,y) ∈ I then h.choose else x

lemma jump_of_mem (sw : Switches S B I) (e : X × X) (he : e ∈ I) :
    jump I e.1 = e.2 := by
  classical
  have ex : ∃ y, (e.1,y) ∈ I := ⟨e.2,he⟩
  rw [jump,dite_eq_left ex]
  exact (sw.next _ ex.choose_spec).right_eq (sw.next e he)

omit [LinearOrder X] in
lemma jump_of_fixed {A : Finset X} (fix : fixedKey B I A) (x : X) (hx : x ∈ A) :
    jump I x = x := by
  classical
  have skip : ¬ ∃ y, (x,y) ∈ I := by
    rintro ⟨y,hy⟩
    exact fix.2 (x,y) hy hx
  rw [jump,dite_eq_right skip]

def board (I : Finset (X × X)) (size : B.card = n) (i : Fin n) (b : Bool) : X :=
  if b then jump I (row B size i) else row B size i

lemma board_fixed (size : B.card = n) {A : Finset X} (fix : fixedKey B I A)
    (x : X) (hx : x ∈ A) (b : Bool) :
    board I size (addr size x (fix.1 hx)) b = x := by
  rw [board,row_addr,jump_of_fixed fix x hx,ite_self]

lemma board_switch (sw : Switches S B I) (size : B.card = n)
    (e) (he : e ∈ I) (b : Bool) :
    board I size (addr size e.1 (sw.left e he)) b = if b then e.2 else e.1 := by
  rw [board,row_addr,jump_of_mem sw e he]

theorem board_order (sw : Switches S B I) (size : B.card = n) (v : Fin n → Bool) :
    ∃ U ⊆ S, ∃ hu : U.card = n, ∀ i, row U hu i = board I size i (v i) := by
  classical
  let f := fun x => if hx : x ∈ B then
      board I size (addr size x hx) (v (addr size x hx)) else x
  have spec (x) (hx : x ∈ B) : f x = x ∨ (x,f x) ∈ I := by
    dsimp only [f]
    rw [dite_eq_left hx,board,row_addr]
    split
    · unfold jump
      split
      · rename_i h
        exact Or.inr h.choose_spec
      exact Or.inl rfl
    exact Or.inl rfl
  have inc : StrictMonoOn f ↑B := by
    intro x hx y hy hxy
    have le : y ≤ f y := by
      rcases spec y hy with h | h
      · exact h.ge
      exact (sw.next _ h).lt.le
    refine lt_of_lt_of_le ?_ le
    rcases spec x hx with h | h
    · rwa [h]
    rcases lt_trichotomy (f x) y with h1|h1|h1
    · exact h1
    · exact (sw.right _ h (h1.symm ▸ hy)).elim
    exact ((sw.next _ h).no_between (sw.sub hy) hxy h1).elim
  obtain ⟨hu,eq⟩ := row_image size inc
  refine ⟨B.image f,?_,hu,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rcases spec x hx with h | h
    · exact h.symm ▸ sw.sub hx
    exact (sw.next _ h).right
  · intro i
    rw [eq]
    dsimp only [f]
    rw [dite_eq_left (row_spec size i).1,addr_row]

end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

abbrev Key (Y : Type*) (k : ℕ) (J : Type*) := (Fin k → Option Y) × J
abbrev Profile (Y : Type*) (k : ℕ) (J : Type*) := Key Y k J → Y → Bool

variable {X Y Z J H : Type*} {n k : ℕ}

def readRows [DecidableEq X] (g : Y → X) (a : Fin k → Option Y) : Finset X :=
  univ.biUnion fun i => ((a i).map g).toFinset

lemma read_mem [DecidableEq X] {g : Y → X} {a : Fin k → Option Y} {x : X} :
    x ∈ readRows g a ↔ ∃ i y, a i = some y ∧ g y = x := by
  simp only [readRows,mem_biUnion,mem_univ,true_and,Option.mem_toFinset,Option.mem_map]
  simp only [Option.mem_def]

lemma read_size [DecidableEq X] (g : Y → X) (a : Fin k → Option Y) :
    (readRows g a).card ≤ k := by
  have bound (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) :
      ((a i).map g).toFinset.card ≤ 1 := by
    cases (a i).map g <;> simp
  simpa only [readRows,card_univ,Fintype.card_fin,Nat.mul_one] using
    card_biUnion_le_card_mul univ (fun i => ((a i).map g).toFinset) 1 bound

lemma read_map [DecidableEq X] (g : Y → X) (f : Z → Y) (a : Fin k → Option Z) :
    readRows g (fun i => (a i).map f) = readRows (g ∘ f) a := by
  simp only [readRows,Option.map_map]

def project (P : Profile (Fin n × Bool) k J) (v : Fin n → Bool) :
    Profile (Fin n) k J :=
  fun a i => P (fun r => (a.1 r).map fun z => (z,v z),a.2) (i,v i)

def family (P : Profile (Fin n × Bool) k J) : Finset (Profile (Fin n) k J) := by
  classical
  exact univ.image (project P)

lemma family_mem {P : Profile (Fin n × Bool) k J} {T : Profile (Fin n) k J} :
    T ∈ family P ↔ ∃ v, project P v = T := by
  classical
  simp [family]

variable [LinearOrder X] {B S A : Finset X} {I : Finset (X × X)}

lemma read_rows_subset (size : B.card = n) (a : Fin k → Option (Fin n)) :
    readRows (row B size) a ⊆ B := by
  intro x hx
  obtain ⟨i,y,_,rfl⟩ := read_mem.mp hx
  exact (row_spec size y).1

theorem code_fixed (size : B.card = n) (fix : fixedKey B I A) (small : A.card ≤ k) :
    ∃ a : Fin k → Option (Fin n), ∀ v : Fin n → Bool,
      readRows (fun i => board I size i (v i)) a = A := by
  classical
  let a := fun i : Fin k => if h : i.val < A.card then
    some (addr size (exists_pos h).choose (fix.1 (exists_pos h).choose_spec.1)) else none
  refine ⟨a,fun v => ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,y,hy,rfl⟩ := read_mem.mp hx
    dsimp only [a] at hy
    split at hy
    · rename_i h
      rw [← Option.some.inj hy,board_fixed size fix _ (exists_pos h).choose_spec.1]
      exact (exists_pos h).choose_spec.1
    contradiction
  · intro hx
    have h := pos_lt hx
    let i : Fin k := ⟨pos A x,lt_of_lt_of_le h small⟩
    have t : i.val < A.card := h
    let z := (exists_pos t).choose
    have hz : z ∈ A := (exists_pos t).choose_spec.1
    have e : z = x := pos_inj A hz hx (exists_pos t).choose_spec.2
    refine read_mem.mpr ⟨i,addr size z (fix.1 hz),?_,?_⟩
    · exact dite_eq_left t
    · rw [board_fixed size fix z hz,e]

namespace Problem
variable (D : Problem X H J)

def profile (k : ℕ) (g : Y → X) : Profile Y k J :=
  fun a i => D.test (D.pick (readRows g a.1) a.2) (g i)

lemma profile_project (g : Fin n × Bool → X) (v : Fin n → Bool) :
    project (D.profile k g) v = D.profile k (fun i => g (i,v i)) := by
  funext a i
  simp only [project,profile,read_map,Function.comp_def]

def both (I : Finset (X × X)) (size : B.card = n) (k : ℕ) :
    Profile (Fin n × Bool) k J :=
  D.profile k (fun t => board I size t.1 t.2)

lemma both_project (I : Finset (X × X)) (size : B.card = n) (k : ℕ) (v : Fin n → Bool) :
    project (D.both I size k) v = D.profile k (fun i => board I size i (v i)) :=
  D.profile_project _ _

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

variable {X H J : Type*} [LinearOrder X]
  {S B W : Finset X} {I R : Finset (X × X)} {n k m : ℕ}

def flags (size : B.card = n) (R : Finset (X × X)) (i : Fin n) : Bool := by
  classical
  exact decide (∃ y, (row B size i,y) ∈ R)

lemma flags_at (sw : Switches S B I) (size : B.card = n)
    (hr : R ⊆ I) (e) (he : e ∈ I) :
    flags size R (addr size e.1 (sw.left e he)) = true ↔ e ∈ R := by
  classical
  simp only [flags,decide_eq_true_eq,row_addr]
  refine ⟨?_,fun h => ⟨e.2,h⟩⟩
  rintro ⟨y,hy⟩
  have eq : y = e.2 := (sw.next _ (hr hy)).right_eq (sw.next e he)
  simpa only [eq,Prod.mk.eta] using hy

namespace Problem
variable (D : Problem X H J)

lemma same_switch (sw : Switches S B I) (rev : D.reveals B I k)
    (size : B.card = n) {v w : Fin n → Bool}
    (eq : project (D.both I size k) v = project (D.both I size k) w)
    (e) (he : e ∈ I) :
    v (addr size e.1 (sw.left e he)) = w (addr size e.1 (sw.left e he)) := by
  obtain ⟨A,fix,small,j,neq⟩ := rev e he
  obtain ⟨a,ha⟩ := code_fixed size fix small
  let i := addr size e.1 (sw.left e he)
  rw [D.both_project,D.both_project] at eq
  have value := congrFun (congrFun eq (a,j)) i
  simp only [profile,ha v,ha w,i,board_switch sw size e he] at value
  split at value <;> split at value
  · simp_all only
  · exact (neq value.symm).elim
  · exact (neq value).elim
  · rename_i h1 h2
    exact (Bool.eq_false_iff.mpr h1).trans (Bool.eq_false_iff.mpr h2).symm

theorem many_profiles (sw : Switches S B I) (rev : D.reveals B I k)
    (size : B.card = n) :
    2^I.card ≤ (family (D.both I size k)).card := by
  classical
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun R => project (D.both I size k) (flags size R))
    (fun R _ => family_mem.mpr ⟨flags size R,rfl⟩) ?_
  intro R hr T ht heq
  have rs := mem_powerset.mp hr
  have ts := mem_powerset.mp ht
  ext e
  by_cases he : e ∈ I
  · rw [← flags_at sw size rs e he,← flags_at sw size ts e he,
      D.same_switch sw rev size heq e he]
  exact iff_of_false (fun h => he (rs h)) (fun h => he (ts h))

def action (size : B.card = n) (paint : Profile (Fin n) k J → Key (Fin n) k J) : H :=
  let a := paint (D.profile k (row B size))
  D.pick (readRows (row B size) a.1) a.2

lemma action_offer (size : B.card = n) (paint : Profile (Fin n) k J → Key (Fin n) k J) :
    D.offer B k (D.action size paint) := by
  let a := paint (D.profile k (row B size))
  exact ⟨_,read_rows_subset size a.1,read_size _ _,a.2,rfl⟩

theorem exact_action (sw : Switches S B I) (rev : D.reveals B I k)
    (size : B.card = n) (im : I.card = m) (fw : fixedKey B I W)
    (small : W.card ≤ k) (j : J)
    (paint : Profile (Fin n) k J → Key (Fin n) k J)
    (rich : ∀ P, 2^m ≤ (family P).card →
      ∀ a, ∃ t ∈ family P, paint t = a) :
    ∃ U ⊆ S, ∃ hu : U.card = n, D.action hu paint = D.pick W j := by
  have many := D.many_profiles sw rev size
  rw [im] at many
  obtain ⟨a,ha⟩ := code_fixed size fw small
  obtain ⟨t,ht,hit⟩ := rich (D.both I size k) many (a,j)
  obtain ⟨v,rfl⟩ := family_mem.mp ht
  obtain ⟨U,sub,hu,eq⟩ := board_order sw size v
  refine ⟨U,sub,hu,?_⟩
  rw [D.both_project] at hit
  simp only [action,funext eq,hit,ha v]

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset

private lemma first_terms (x n : ℕ) : (x+n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x n,pow_succ (x+1) (n+1)]
    calc
      _ ≤ (x+(n+1)+1)*(x^n*x)+(n+1)*x^n := Nat.le_add_right _ _
      _ = (x+n+1)*x^n*(x+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma miss_half {c : ℕ} (hc : 0 < c) : 2*(c-1)^c ≤ c^c := by
  cases c with
  | zero => omega
  | succ x =>
    rw [Nat.succ_sub_one,pow_succ x,mul_left_comm]
    calc
      _ = (x+x)*x^x := by ring
      _ ≤ (x+x+1)*x^x := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ _ := first_terms x x

lemma miss_times {c a t : ℕ} (hc : 0 < c) (h : c*t ≤ a) :
    2^t*(c-1)^a ≤ c^a := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add c,← mul_assoc,pow_mul,pow_mul c,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (miss_half hc) _)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable {V J I : Type*} [Fintype V] [Fintype J]

lemma count_avoiding [DecidableEq V] (R : Finset V) (j : J) (bad : Finset (V → J))
    (avoid : ∀ f ∈ bad, ∀ x ∈ R, f x ≠ j) :
    bad.card ≤ (Fintype.card J-1)^R.card *
      Fintype.card J^(Fintype.card V-R.card) := by
  classical
  let g : ↥bad → (↥R → {y : J // y ≠ j}) × ({x : V // x ∉ R} → J) :=
    fun f => (fun x => ⟨f.val x.val,avoid f.val f.property x.val x.property⟩,
      fun x => f.val x.val)
  have inj : Function.Injective g := by
    intro f h eq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ R
    · exact congrArg (fun v => (v.1 (⟨x,hx⟩ : ↥R)).val) eq
    · exact congrArg (fun v => v.2 (⟨x,hx⟩ : {x : V // x ∉ R})) eq
  have u := Fintype.card_le_of_injective g inj
  have neq : Fintype.card {y : J // y ≠ j} = Fintype.card J-1 := by
    rw [Fintype.card_subtype_compl (fun y => y = j),Fintype.card_subtype_eq]
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,neq,
    Fintype.card_subtype_compl (fun x => x ∈ R),Fintype.card_coe] at u
  exact u

theorem simultaneous [Fintype I] [Nonempty J] (sets : I → Finset V)
    (t a : ℕ) (size : Fintype.card J*t ≤ a)
    (few : Fintype.card I*Fintype.card J < 2^t) :
    ∃ paint : V → J, ∀ i, a ≤ (sets i).card →
      ∀ j, ∃ x ∈ sets i, paint x = j := by
  classical
  let c := Fintype.card J
  let b := c^Fintype.card V
  have hc : 0 < c := Fintype.card_pos
  have hb : 0 < b := Nat.pow_pos hc
  let bad := fun q : I × J => (univ : Finset (V → J)).filter fun f =>
    a ≤ (sets q.1).card ∧ ∀ x ∈ sets q.1, f x ≠ q.2
  have small (q : I × J) (_ : q ∈ (univ : Finset (I × J))) :
      (bad q).card ≤ b/2^t := by
    apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
    rw [mul_comm]
    by_cases ne : (bad q).Nonempty
    · obtain ⟨f,hf⟩ := ne
      have lo := (mem_filter.mp hf).2.1
      have bd := count_avoiding (sets q.1) q.2 (bad q) (fun _ h => (mem_filter.mp h).2.2)
      let n := (sets q.1).card
      calc
        _ ≤ 2^t*((c-1)^n*c^(Fintype.card V-n)) := Nat.mul_le_mul_left _ bd
        _ = (2^t*(c-1)^n)*c^(Fintype.card V-n) := (mul_assoc _ _ _).symm
        _ ≤ c^n * c^(Fintype.card V-n) := Nat.mul_le_mul_right _ (miss_times hc (size.trans lo))
        _ = b := by rw [← pow_add,Nat.add_sub_of_le (card_le_univ _)]
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
      exact Nat.zero_le _
  have union : (univ.biUnion bad).card < (univ : Finset (V → J)).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul univ bad _ small)
    rw [card_univ,Fintype.card_prod,card_univ,Fintype.card_fun]
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [mul_assoc]
    calc
      _ ≤ (Fintype.card I*c)*b := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ < 2^t*b := Nat.mul_lt_mul_of_pos_right few hb
      _ = b*2^t := mul_comm _ _
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card union
  refine ⟨f,fun i hi j => ?_⟩
  by_contra! skip
  exact good (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,skip⟩⟩)

end ProperList
end

section
namespace ProperList
noncomputable section

def letters (n k c : ℕ) := (n+1)^k*c

def enough (n k c m : ℕ) : Prop :=
  letters n k c * (2*n*letters (2*n) k c + letters n k c) ≤ 2^m

variable {J Y : Type*} [Fintype J] {n k m : ℕ}

lemma key_size [Fintype Y] [DecidableEq Y] :
    Fintype.card (Key Y k J) = letters (Fintype.card Y) k (Fintype.card J) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  rfl

lemma profile_size [Fintype Y] [DecidableEq Y] [DecidableEq J] :
    Fintype.card (Profile Y k J) =
      2^(Fintype.card Y * letters (Fintype.card Y) k (Fintype.card J)) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,key_size,pow_mul]

theorem paint_exists [Nonempty J] (h : enough n k (Fintype.card J) m) :
    ∃ paint : Profile (Fin n) k J → Key (Fin n) k J,
      ∀ P, 2^m ≤ (family P).card → ∀ a, ∃ T ∈ family P, paint T = a := by
  classical
  let b := 2*n*letters (2*n) k (Fintype.card J)
  let c := letters n k (Fintype.card J)
  apply simultaneous (fun P : Profile (Fin n × Bool) k J => family P) (b+c) (2^m)
  · rw [key_size,Fintype.card_fin]
    exact h
  · rw [profile_size,key_size,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Nat.mul_comm n 2,pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.pow_pos (by decide))

end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

def threshold (k m : ℕ) := (4*k+9)*m + 2*k
def limit (k m : ℕ) := (threshold k m + k + 2 + 2*(k+1))*(k+1)
def width (k m : ℕ) := limit k m + 1
def bound (k m : ℕ) := width k m + m

lemma room_for_rows (k m : ℕ) : k+(k+1)*m ≤ width k m := by
  unfold width limit threshold
  apply le_trans _ (Nat.le_succ _)
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have := Nat.mul_le_mul_right m (by omega : k+1 ≤ 4*k+9)
  omega

namespace Problem
variable {X H J : Type*} (D : Problem X H J) {k m n : ℕ}

structure Compress (k t : ℕ) (L : Finset X → H) : Prop where
  consistent : ∀ U, (∃ h, D.fits U h) → D.fits U (L U)
  from_list : ∀ U, D.ready U k → D.offer U k (L U)
  success : ∀ S, D.ready S k →
    ∃ U ⊆ S, U.card ≤ t ∧ D.offer U k (L U) ∧ D.fits S (L U)

lemma choose_decoder [Nonempty J] (k : ℕ) (good : Finset X → H → Prop)
    (sound : ∀ U h, good U h → D.fits U h ∧ D.offer U k h) :
    ∃ L : Finset X → H, ∀ U, ((∃ h, good U h) → good U (L U)) ∧
      (D.ready U k → D.offer U k (L U)) ∧ ((∃ h, D.fits U h) → D.fits U (L U)) := by
  classical
  suffices ∀ U, ∃ z, ((∃ h, good U h) → good U z) ∧
      (D.ready U k → D.offer U k z) ∧ ((∃ h, D.fits U h) → D.fits U z) from
    Classical.axiomOfChoice this
  intro U
  by_cases g : ∃ h, good U h
  · obtain ⟨z,hz⟩ := g
    exact ⟨z,fun _ => hz,fun _ => (sound U z hz).2,fun _ => (sound U z hz).1⟩
  by_cases r : D.ready U k
  · obtain ⟨z,ho,hs⟩ := r
    exact ⟨z,fun h => (g h).elim,fun _ => ho,fun _ => hs⟩
  by_cases s : ∃ h, D.fits U h
  · obtain ⟨z,hz⟩ := s
    exact ⟨z,fun h => (g h).elim,fun h => (r h).elim,fun _ => hz⟩
  exact ⟨D.pick ∅ (Classical.ofNonempty),fun h => (g h).elim,
    fun h => (r h).elim,fun h => (s h).elim⟩

variable [LinearOrder X]

def firstChoice (paint : Profile (Fin n) k J → Key (Fin n) k J)
    (U : Finset X) (h : H) : Prop :=
  if hu : U.card = n then h = D.action hu paint ∧ D.fits U h else D.preferred U k h

lemma first_sound (paint : Profile (Fin n) k J → Key (Fin n) k J)
    (U : Finset X) (h : H) (a : D.firstChoice paint U h) :
    D.fits U h ∧ D.offer U k h := by
  unfold firstChoice at a
  split at a
  · rename_i hu
    exact ⟨a.2,a.1.symm ▸ D.action_offer hu paint⟩
  exact ⟨a.1,D.preferred_offer a⟩

theorem erase_ordered [Fintype J] [Nonempty J]
    (h : enough (width k m) k (Fintype.card J) m) :
    ∃ L, D.Compress k (bound k m) L := by
  obtain ⟨paint,rich⟩ := paint_exists h
  obtain ⟨L,hl⟩ := D.choose_decoder k _ (D.first_sound paint)
  refine ⟨L,fun U => (hl U).2.2,fun U => (hl U).2.1,?_⟩
  intro S hs
  by_cases all : S.card ≤ bound k m
  · exact ⟨S,Subset.rfl,all,(hl S).2.1 hs,(hl S).2.2
      (by obtain ⟨z,_,hz⟩ := hs; exact ⟨z,hz⟩)⟩
  obtain ⟨_,⟨W,hw,small,j,rfl⟩,ok⟩ := hs
  have room : width k m + m ≤ S.card := le_of_not_ge all
  by_cases many : threshold k m ≤ (D.edges S k).card
  · obtain ⟨B,I,sw,size,im,fw,rev⟩ := D.separate hw small many (room_for_rows k m) room
    obtain ⟨U,hu,eq,hit⟩ := D.exact_action sw rev size im fw small j paint rich
    have valid : D.firstChoice paint U (D.pick W j) := by
      rw [firstChoice,dite_eq_left eq]
      exact ⟨hit.symm,fun x hx => ok x (hu hx)⟩
    have chosen := (hl U).1 ⟨_,valid⟩
    have offer := (D.first_sound paint U _ chosen).2
    rw [firstChoice,dite_eq_left eq] at chosen
    refine ⟨U,hu,by rw [eq]; exact Nat.le_add_right _ _,offer,?_⟩
    rwa [chosen.1,hit]
  · have lo : limit k m ≤ S.card := by unfold width at room; omega
    have space : ((D.edges S k).card+k+2+2*(k+1))*(k+1) ≤ limit k m := by
      unfold limit
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨U,hu,le,⟨z,hz⟩,safe⟩ := D.short_message hw small j ok space lo
    have ne : U.card ≠ width k m := by unfold width; omega
    have valid : D.firstChoice paint U z := by rwa [firstChoice,dite_eq_right ne]
    have chosen := (hl U).1 ⟨_,valid⟩
    rw [firstChoice,dite_eq_right ne] at chosen
    exact ⟨U,hu,by unfold bound width; omega,D.preferred_offer chosen,safe _ chosen⟩

end Problem
end
end ProperList
end

section
namespace ProperList

def scale (k b : ℕ) := b + (k+1)*(Nat.log 2 (k+1)+1)

lemma scale_pos (k b : ℕ) : 0 < scale k b := by
  unfold scale
  exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

lemma bound_estimate (k d : ℕ) (pos : 0 < d) :
    bound k (32*d) ≤ 326*(k+1)^2*d := by
  unfold bound width limit threshold
  have h : 0 ≤ (d-1)*(k+1)^2 := Nat.zero_le _
  have hd : d-1+1 = d := by omega
  rw [← hd]
  nlinarith only [h,Nat.zero_le (d-1),Nat.zero_le k,Nat.zero_le (k^2),
    Nat.zero_le ((d-1)*k),Nat.zero_le ((d-1)*k^2)]

lemma easy_exponent {p d q : ℕ} (hp : 0 < p) (hq : p ≤ 2^q) :
    d^p ≤ 2^(q*p+d) := by
  have lo : d ≤ p * 2^(d/p) := (Nat.lt_mul_div_succ d hp).le.trans
    (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  calc
    _ ≤ (2^q*2^(d/p))^p := Nat.pow_le_pow_left (lo.trans (Nat.mul_le_mul_right _ hq)) _
    _ = 2^((q+d/p)*p) := by rw [← pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      rw [Nat.add_mul,Nat.mul_comm (d/p)]
      exact Nat.add_le_add_left (Nat.mul_div_le d p) _)

lemma position_cost {p d q u : ℕ} (hp : 0 < p) (hq : p ≤ 2^q)
    (pd : p ≤ d) (qd : q*p ≤ d) (boundU : u ≤ 2^10*p^2*d) :
    u^p ≤ 2^(14*d) := by
  calc
    _ ≤ (2^10*(2^q)^2*d)^p :=
      Nat.pow_le_pow_left (boundU.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)))) _
    _ = 2^((10+q*2)*p)*d^p := by rw [mul_pow,← pow_mul,← pow_add,pow_mul]
    _ ≤ 2^((10+q*2)*p) * 2^(q*p+d) :=
      Nat.mul_le_mul_left _ (easy_exponent hp hq)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith only [pd,qd])

lemma pass_test {n k c m : ℕ}
    (h : ((2*n+1)^(k+1)*c)^2 ≤ 2^m) : enough n k c m := by
  have a : letters n k c ≤ letters (2*n) k c :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n+1) k)
  have b : letters (2*n) k c ≤ (2*n+1)^(k+1)*c :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))
  unfold enough
  rw [pow_two] at h
  refine le_trans (Nat.mul_le_mul (a.trans b) ?_) h
  calc
    _ ≤ 2*n*letters (2*n) k c + letters (2*n) k c := Nat.add_le_add_left a _
    _ = (2*n+1)^(k+1)*c := by rw [pow_succ]; unfold letters; ring

theorem scale_enough {k b c : ℕ} (hc : c ≤ 2^b) :
    enough (width k (32*scale k b)) k c (32*scale k b) := by
  let p := k+1
  let q := Nat.log 2 p + 1
  let d := scale k b
  let n := width k (32*d)
  have hp : 0 < p := Nat.succ_pos _
  have hd : 0 < d := scale_pos k b
  have hq : p ≤ 2^q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have qd : q*p ≤ d := by rw [Nat.mul_comm]; exact Nat.le_add_left _ _
  have pd : p ≤ d := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) qd
  have bd : b ≤ d := Nat.le_add_right _ _
  have hu : 2*n+1 ≤ 2^10*p^2*d := by
    have hn : n+32*d ≤ 326*p^2*d := bound_estimate k d hd
    have one : 0 < p^2*d := Nat.mul_pos (Nat.pow_pos hp) hd
    nlinarith only [hn,one,Nat.zero_le d]
  have z := position_cost hp hq pd qd hu
  apply pass_test
  calc
    _ ≤ (2^(14*d)*2^b)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul z hc) _
    _ = 2^((14*d+b)*2) := by rw [← pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change (14*d+b)*2 ≤ 32*d; omega)

namespace Problem
variable {X H J : Type*} (D : Problem X H J) [Fintype J] [Nonempty J] {k m b : ℕ}

theorem erase (h : enough (width k m) k (Fintype.card J) m) :
    ∃ L, D.Compress k (bound k m) L := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  exact D.erase_ordered h

theorem remove_side_information (k : ℕ) (cards : Fintype.card J ≤ 2^b) :
    ∃ L, D.Compress k (326*(k+1)^2*scale k b) L := by
  obtain ⟨L,h⟩ := D.erase (scale_enough (k := k) cards)
  refine ⟨L,h.consistent,h.from_list,fun S hs => ?_⟩
  obtain ⟨U,sub,le,ok⟩ := h.success S hs
  exact ⟨U,sub,le.trans (bound_estimate k _ (scale_pos _ _)),ok⟩

end Problem
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

variable {X H J Y Z : Type*} {k n N : ℕ}

def carry (f : Y → Z) (a : Key Y k J) : Key Z k J :=
  (fun i => (a.1 i).map f, a.2)

def restrictTable (P : Profile Z k J) (f : Y → Z) : Profile Y k J :=
  fun a i => P (carry f a) (f i)

variable [LinearOrder X] {S K U V A : Finset X} {x y : X}

lemma row_increasing (hu : U.card = n) : StrictMono (row U hu) := by
  intro i j lt
  apply (pos_lt_iff (row_spec hu i).1 (row_spec hu j).1).mp
  rw [(row_spec hu i).2,(row_spec hu j).2]
  exact lt

theorem lift_rows (hk : K.card = N) (hu : U.card = n) (sub : U ⊆ K) :
    ∃ f : Fin n → Fin N, StrictMono f ∧ row K hk ∘ f = row U hu := by
  let f := fun i => addr hk (row U hu i) (sub (row_spec hu i).1)
  refine ⟨f,?_,?_⟩
  · intro i j lt
    exact (pos_strict (sub (row_spec hu i).1) (row_increasing hu lt))
  · funext i
    exact row_addr hk _ _

theorem choose_rows (hk : K.card = N) {f : Fin n → Fin N} (hf : StrictMono f) :
    ∃ U ⊆ K, ∃ hu : U.card = n, row K hk ∘ f = row U hu := by
  let g := row K hk ∘ f
  let T := univ.image g
  have inc : StrictMono g := (row_increasing hk).comp hf
  have size : T.card = n := by
    rw [show T = univ.image g from rfl,card_image_of_injective _ inc.injective,
      card_univ,Fintype.card_fin]
  refine ⟨T,?_,size,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (row_spec hk (f i)).1
  · apply (orderEmbOfFin_unique size (fun i => mem_image_of_mem g (mem_univ i)) inc).trans
    exact (orderEmbOfFin_unique size (fun i => (row_spec size i).1) (row_increasing size)).symm

lemma code_subset (hu : U.card = n) (ha : A ⊆ U) (small : A.card ≤ k) :
    ∃ a : Fin k → Option (Fin n), readRows (row U hu) a = A := by
  have fix : fixedKey U (∅ : Finset (X × X)) A := ⟨ha,by simp⟩
  obtain ⟨a,eq⟩ := code_fixed hu fix small
  refine ⟨a,?_⟩
  simpa only [board,Bool.false_eq_true,ite_false] using eq (fun _ => false)

lemma read_at (hu : U.card = n) (a : Fin k → Option (Fin n)) (i : Fin n) :
    row U hu i ∈ readRows (row U hu) a ↔ ∃ r, a r = some i := by
  rw [read_mem]
  constructor
  · rintro ⟨r,t,eq,he⟩
    exact ⟨r,eq.trans (congrArg some ((row_increasing hu).injective he))⟩
  · rintro ⟨r,eq⟩
    exact ⟨r,i,eq,rfl⟩

namespace Problem

variable (D : Problem X H J)

def readKey (g : Y → X) (a : Key Y k J) := D.pick (readRows g a.1) a.2

lemma read_carry (g : Z → X) (f : Y → Z) (a : Key Y k J) :
    D.readKey g (carry f a) = D.readKey (g ∘ f) a := by
  simp only [readKey,carry,read_map]

lemma restrict_profile (k : ℕ) (g : Z → X) (f : Y → Z) :
    restrictTable (D.profile k g) f = D.profile k (g ∘ f) := by
  funext a i
  simp only [restrictTable,carry,profile,read_map,Function.comp_def]

lemma sep_from_table (hu : U.card = n) (i j : Fin n) :
    D.sep U k (row U hu i) (row U hu j) ↔
      ∃ a : Key (Fin n) k J, (¬ ∃ r, a.1 r = some i) ∧ (¬ ∃ r, a.1 r = some j) ∧
        D.profile k (row U hu) a i ≠ D.profile k (row U hu) a j := by
  constructor
  · rintro ⟨A,sub,sz,hi,hj,t,h⟩
    obtain ⟨a,rfl⟩ := code_subset hu sub sz
    exact ⟨(a,t),fun he => hi ((read_at hu a i).mpr he),
      fun he => hj ((read_at hu a j).mpr he),h⟩
  · rintro ⟨a,hi,hj,h⟩
    exact ⟨_,read_rows_subset hu a.1,read_size _ _,fun he => hi ((read_at hu a.1 i).mp he),
      fun he => hj ((read_at hu a.1 j).mp he),a.2,h⟩

theorem same_sep (hu : U.card = n) (hv : V.card = n)
    (he : D.profile k (row U hu) = D.profile k (row V hv))
    {a b c d : X} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ V) (hd : d ∈ V)
    (ac : pos U a = pos V c) (bd : pos U b = pos V d) :
    D.sep U k a b ↔ D.sep V k c d := by
  have f := D.sep_from_table (k := k) hu (addr hu a ha) (addr hu b hb)
  have g := D.sep_from_table (k := k) hv (addr hv c hc) (addr hv d hd)
  rw [row_addr,row_addr,he,show addr hu a ha = addr hv c hc from Fin.ext ac,
    show addr hu b hb = addr hv d hd from Fin.ext bd] at f
  rw [row_addr,row_addr] at g
  exact f.trans g.symm

omit [LinearOrder X] in
lemma sep_up (h : D.sep U k x y) (sub : U ⊆ S) : D.sep S k x y := by
  obtain ⟨A,ha,r⟩ := h
  exact ⟨A,ha.trans sub,r⟩

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

abbrev Request (n N k : ℕ) (J : Type*) :=
  Profile (Fin N) k J × Key (Fin n) k J × Key (Fin N) k J

variable {n N k m l : ℕ} {J H X : Type*}

def fibre (q : Request n N k J) : Finset (Profile (Fin n) k J) := by
  classical
  exact (univ.filter fun f : Fin n → Fin N => StrictMono f ∧
    carry f q.2.1 = q.2.2).image (restrictTable q.1)

lemma mem_fibre {q : Request n N k J} {t : Profile (Fin n) k J} :
    t ∈ fibre q ↔ ∃ f : Fin n → Fin N, StrictMono f ∧
    carry f q.2.1 = q.2.2 ∧ restrictTable q.1 f = t := by
  classical
  simp only [fibre,mem_image,mem_filter,mem_univ,true_and,and_assoc]

def paints (n N k c l : ℕ) : Prop :=
  letters n k c * (N*letters N k c + letters n k c + letters N k c + letters n k c) ≤ 2^l

def stores (n N k c l m : ℕ) : Prop :=
  letters n k c * letters N k c * 2^l ≤ 2^m

def completePaint (N l : ℕ) (paint : Profile (Fin n) k J → Key (Fin n) k J) :=
  ∀ q : Request n N k J, 2^l ≤ (fibre q).card → ∀ a, ∃ t ∈ fibre q, paint t = a

theorem colour_fibres [Fintype J] [Nonempty J] (h : paints n N k (Fintype.card J) l) :
    ∃ paint : Profile (Fin n) k J → Key (Fin n) k J, completePaint N l paint := by
  classical
  let b := N*letters N k (Fintype.card J)
  let a := letters n k (Fintype.card J)
  let c := letters N k (Fintype.card J)
  unfold completePaint
  apply simultaneous (fun q : Request n N k J => fibre q) (b+a+c+a) (2^l)
  · rw [key_size,Fintype.card_fin]
    exact h
  · rw [Fintype.card_prod,profile_size,Fintype.card_prod,key_size,key_size,Fintype.card_fin,
      Fintype.card_fin,pow_add,pow_add,pow_add]
    change 2^b * (a*c)*a < 2^b*2^a*2^c*2^a
    rw [← mul_assoc]
    have up : 2^b*a*c ≤ 2^b*2^a*2^c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ up)
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
          (Nat.pow_pos (by decide))))

private lemma big_fibre {A V : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (z : Finset V) (f : A → Finset V) (s : A → Prop)
    (contains : ∀ x ∈ z, ∃ a, s a ∧ x ∈ f a)
    (many : Fintype.card A * 2^l ≤ z.card) : ∃ a, s a ∧ 2^l ≤ (f a).card := by
  classical
  by_contra! low
  let g := fun a => if s a then f a else ∅
  have sub : z ⊆ univ.biUnion g := by
    intro x hx
    obtain ⟨a,ha,mem⟩ := contains x hx
    exact mem_biUnion.mpr ⟨a,mem_univ _,by simpa only [g,ite_eq_left ha] using mem⟩
  have bd : (univ.biUnion g).card < Fintype.card A * 2^l := by
    apply lt_of_le_of_lt card_biUnion_le
    have lt (a : A) (_ : a ∈ (univ : Finset A)) : (g a).card < 2^l := by
      unfold g
      split
      · exact low a (by assumption)
      · rw [card_empty]
        exact Nat.pow_pos (by decide)
    simpa using (sum_lt_sum_of_nonempty univ_nonempty lt)
  exact (not_lt_of_ge (many.trans (card_le_card sub))) bd

namespace Problem
variable [LinearOrder X] (D : Problem X H J) {K W : Finset X}

def ample (K W : Finset X) (n k m : ℕ) : Prop :=
  ∃ z : Finset (Profile (Fin n) k J), 2^m ≤ z.card ∧
    ∀ t ∈ z, ∃ U ⊆ K, W ⊆ U ∧ ∃ hu : U.card = n, D.profile k (row U hu) = t

theorem ample_action [Fintype J] [Nonempty J]
    (hk : K.card = N) (many : D.ample K W n k m) (small : W.card ≤ k) (j : J)
    (st : stores n N k (Fintype.card J) l m)
    (paint : Profile (Fin n) k J → Key (Fin n) k J) (full : completePaint N l paint) :
    ∃ U ⊆ K, ∃ hu : U.card = n, D.action hu paint = D.pick W j := by
  classical
  obtain ⟨z,large,realize⟩ := many
  let R := row K hk
  let P := D.profile k R
  let A := Key (Fin n) k J × Key (Fin N) k J
  let valid := fun a : A => D.readKey R a.2 = D.pick W j
  have contains (t) (ht : t ∈ z) : ∃ a : A, valid a ∧ t ∈ fibre (P,a) := by
    obtain ⟨U,sub,hw,hu,rfl⟩ := realize t ht
    obtain ⟨a,ha⟩ := code_subset hu hw small
    obtain ⟨f,hf,ef⟩ := lift_rows hk hu sub
    refine ⟨((a,j),carry f (a,j)),?_,mem_fibre.mpr ⟨f,hf,rfl,?_⟩⟩
    · change D.readKey (row K hk) (carry f (a,j)) = D.pick W j
      rw [D.read_carry,ef]
      exact congrArg (fun r => D.pick r j) ha
    · exact (D.restrict_profile k _ f).trans (congrArg (D.profile k) ef)
  have rooms : Fintype.card A * 2^l ≤ z.card := by
    unfold A
    rw [Fintype.card_prod,key_size,key_size,Fintype.card_fin,Fintype.card_fin]
    exact le_trans st large
  obtain ⟨a,ha,big⟩ := big_fibre z (fun a : A => fibre (P,a)) valid contains rooms
  obtain ⟨t,ht,eq⟩ := full (P,a) big a.1
  obtain ⟨f,hf,carryEq,subEq⟩ := mem_fibre.mp ht
  obtain ⟨U,sub,hu,ef⟩ := choose_rows hk hf
  refine ⟨U,sub,hu,?_⟩
  have read : paint (D.profile k (row U hu)) = a.1 := by
    rw [← ef,← D.restrict_profile]
    exact subEq.symm ▸ eq
  change D.readKey (row U hu) (paint (D.profile k (row U hu))) = D.pick W j
  rw [read,← ef,← D.read_carry,carryEq]
  exact ha

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

variable {X H J : Type*} [LinearOrder X] {S U P W : Finset X} {k p c cap : ℕ} {Q : Finset ℕ}

def guards (S : Finset X) (Q : Finset ℕ) (p c : ℕ) : Finset X :=
  S.filter fun x => pos S x / p ∈ Q ∧
    (pos S x % p = 0 ∨ pos S x % p = (c+1) % p)

lemma guards_card (S : Finset X) (Q : Finset ℕ) (p c : ℕ) :
    (guards S Q p c).card ≤ Q.card*2 := by
  let r : Finset ℕ := {0,(c+1) % p}
  have cr : r.card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
  apply le_trans _ (Nat.mul_le_mul_left Q.card cr)
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => (pos S x/p,pos S x % p)) ?_ ?_
  · intro x hx
    obtain ⟨_,b,t⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨b,by simpa only [r,mem_insert,mem_singleton] using t⟩
  · intro x hx y hy he
    apply pos_inj S (mem_filter.mp hx).1 (mem_filter.mp hy).1
    have a : pos S x / p = pos S y / p := congrArg Prod.fst he
    have b : pos S x % p = pos S y % p := congrArg Prod.snd he
    exact (Nat.div_add_mod _ p).symm.trans (by rw [a,b,Nat.div_add_mod])

lemma Kept.entire (keep : Kept S P U p c) (hp : 0 < p) (mark : guards S Q p c ⊆ P)
    (x : X) (hx : x ∈ S) (q : pos S x / p ∈ Q) : x ∈ U := by
  classical
  by_contra out
  let F := S.filter fun t => pos S t / p ∈ Q ∧ t ∉ U
  have ne : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,q,out⟩⟩
  let y := F.min' ne
  have hy : y ∈ F := F.min'_mem ne
  obtain ⟨ys,yq,yu⟩ := mem_filter.mp hy
  have nomark : ¬ (pos S y % p = 0 ∨ pos S y % p = (c+1) % p) :=
    fun h => yu (keep.hold (mark (mem_filter.mpr ⟨ys,yq,h⟩)))
  obtain ⟨a,b⟩ := not_or.mp nomark
  obtain ⟨z,hz⟩ := prev_of_pos ys (Nat.pos_of_ne_zero fun he => yu (keep.first y ys he))
  have div : pos S z / p = pos S y / p := by
    have succ := hz.index
    have t := Nat.mod_add_div (pos S y) p
    have l := Nat.mod_lt (pos S y) hp
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul,Nat.mul_comm (pos S y/p)]; omega
  have zu : z ∈ U := by
    by_contra bad
    exact (not_le_of_gt hz.lt) (F.min'_le z (mem_filter.mpr ⟨hz.left,div.symm ▸ yq,bad⟩))
  have e := keep.gap z y hz zu yu
  rw [keep.same z zu] at e
  apply b
  rw [hz.index,← Nat.mod_add_mod, e]

namespace Problem
variable (D : Problem X H J)

def ends (S : Finset X) (k : ℕ) :=
  ((D.edges S k).image Prod.snd).image (pos S)

def blocks (S : Finset X) (k : ℕ) := (D.ends S k).image (fun i => i/(k+1))

lemma ends_range : D.ends S k ⊆ range S.card := by
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (pos_lt ((D.mem_edges).mp he).1.right)

lemma end_iff {x y : X} (h : Next S x y) :
    pos S y ∈ D.ends S k ↔ D.sep S k x y := by
  refine ⟨?_,fun a => mem_image_of_mem _ (mem_image_of_mem Prod.snd
    (show (x,y) ∈ D.edges S k from (D.mem_edges).mpr ⟨h,a⟩))⟩
  intro hi
  obtain ⟨z,hz,eq⟩ := mem_image.mp hi
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hz
  obtain ⟨hn,hsep⟩ := D.mem_edges.mp he
  change Next S a b at hn
  change pos S b = pos S y at eq
  have e := pos_inj S hn.right h.right eq
  subst b
  have ea := hn.left_eq h
  exact ea ▸ hsep

theorem short_blocks (hw : W ⊆ S) (small : W.card ≤ k) (j : J)
    (ok : D.fits S (D.pick W j))
    (space : ((D.blocks S k).card*2+k+2+2*(k+1))*(k+1) ≤ cap)
    (long : cap ≤ S.card) :
    ∃ U ⊆ S, U.card ≤ cap ∧ (∃ h, D.preferred U k h) ∧
      ∀ h, D.preferred U k h → D.fits S h := by
  let p := k+1
  have miss : (W.image (fun x => pos S x % p)).card < (range p).card := by
    rw [card_range]
    exact card_image_le.trans_lt (Nat.lt_succ_of_le small)
  obtain ⟨c,hc,no⟩ := exists_mem_notMem_of_card_lt_card miss
  let Q := D.blocks S k
  let P := guards S Q p c ∪ W
  have sub : P ⊆ S := union_subset (filter_subset _ _) hw
  have sz : P.card ≤ Q.card*2+k :=
    (card_union_le _ _).trans (Nat.add_le_add (guards_card _ _ _ _) small)
  have bd : (P.card+2+2*p)*p ≤ cap :=
    (Nat.mul_le_mul_right _ (show P.card+2+2*p ≤ Q.card*2+k+2+2*p by omega)).trans space
  obtain ⟨U,keep,le,eq⟩ := prescribe sub (mem_range.mp hc) (bd.trans long)
  let R := (D.edges S k).image Prod.snd
  have hold : R ⊆ U := by
    intro x hx
    have xs : x ∈ S := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact ((D.mem_edges).mp he).1.right
    exact keep.entire (Nat.succ_pos _) (show guards S Q p c ⊆ P from subset_union_left)
      x xs (mem_image_of_mem _ (mem_image_of_mem _ hx))
  have ku : Kept S R U p (U.card / p % p) := by
    rw [eq]
    exact ⟨keep.sub,hold,keep.first,keep.same,keep.gap⟩
  have ws : W ⊆ U := subset_union_right.trans keep.hold
  refine ⟨U,keep.sub,le.trans bd,⟨D.pick W j,fun x hx => ok x (keep.sub hx),W,ws,
    small,?_,j,rfl⟩,fun _ h => D.no_first_error (Subset.rfl : R ⊆ R) ku h⟩
  intro x hx
  change pos U x % p ≠ U.card / p % p
  rw [keep.same x (ws hx),eq]
  exact fun he => no (mem_image.mpr ⟨x,hx,he⟩)

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset

def Apart (I : Finset ℕ) : Prop :=
  ∀ q ∈ I, ∀ t ∈ I, q < t → q+10 ≤ t

def Turn (M : Finset ℕ) (p N q i : ℕ) : Prop :=
  5 ≤ q ∧ (q+5)*p ≤ N ∧ q*p ≤ i ∧ i+1 < (q+1)*p ∧
    ¬ (i ∈ M ↔ i+1 ∈ M)

variable {M I : Finset ℕ} {p N m q : ℕ}

lemma full_mass
    (all : ∀ q ∈ I, Ico (q*p) ((q+1)*p) ⊆ M) :
    I.card*p ≤ M.card := by
  rw [← card_range p,← card_product]
  refine card_le_card_of_injOn (fun z : ℕ × ℕ => z.1*p+z.2) ?_ ?_
  · rintro ⟨i,j⟩ hij
    obtain ⟨a,b⟩ := mem_product.mp hij
    exact all i a (mem_Ico.mpr ⟨Nat.le_add_right _ _,
      by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (mem_range.mp b) _⟩)
  · rintro ⟨i,j⟩ h ⟨a,b⟩ g e
    change i*p+j = a*p+b at e
    have jlt := mem_range.mp (mem_product.mp h).2
    have blt := mem_range.mp (mem_product.mp g).2
    have l : (i*p+j)/p = i := Nat.div_eq_of_lt_le
      (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left jlt _)
    have r : (a*p+b)/p = a := Nat.div_eq_of_lt_le
      (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left blt _)
    have eq := l.symm.trans ((congrArg (· / p) e).trans r)
    subst a
    exact Prod.ext rfl (Nat.add_left_cancel e)

private lemma change_inside {l r : ℕ}
    (mix : ∃ x ∈ Ico l r, x ∈ M) (blank : ¬ Ico l r ⊆ M) :
    ∃ i, l ≤ i ∧ i+1 < r ∧ ¬ (i ∈ M ↔ i+1 ∈ M) := by
  by_contra bad
  have step (i : ℕ) (lo : l ≤ i) (hi : i+1 < r) : i ∈ M ↔ i+1 ∈ M :=
    Classical.byContradiction fun fail => bad ⟨i,lo,hi,fail⟩
  have same (i : ℕ) (lo : l ≤ i) (hi : i < r) : l ∈ M ↔ i ∈ M := by
    induction i,lo using Nat.le_induction with
    | base => rfl
    | succ i h ih => exact (ih (by omega)).trans (step i h hi)
  obtain ⟨x,hx,hm⟩ := mix
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  apply blank
  intro y hy
  exact (same y (mem_Ico.mp hy).1 (mem_Ico.mp hy).2).mp ((same x a b).mpr hm)

theorem mixed_blocks (hp : 0 < p) (_hm : 0 < m) (sub : M ⊆ range N)
    (mass : M.card ≤ 11*m*p)
    (many : 128*m ≤ (M.image fun x => x/p).card) :
    ∃ I : Finset ℕ, I.card = 4*m ∧ Apart I ∧ ∀ q ∈ I, ∃ i, Turn M p N q i := by
  let Q := M.image (fun x => x/p)
  let F := Q.filter fun q => Ico (q*p) ((q+1)*p) ⊆ M
  have fc : F.card ≤ 11*m := Nat.le_of_mul_le_mul_right
    ((full_mass (I := F) (M := M) (fun _ h => (mem_filter.mp h).2)).trans mass) hp
  let T := range 5 ∪ Ico (N/p-5) (N/p+1)
  have tc : T.card ≤ 11 := by
    apply (card_union_le _ _).trans
    rw [card_range,Nat.card_Ico]
    omega
  let V := Q \ (F ∪ T)
  have size : (2*10+1)*(4*m) ≤ V.card := by
    have b := card_union_le F T
    change 128*m ≤ Q.card at many
    exact le_trans (by omega : (2*10+1)*(4*m) ≤ Q.card-(F ∪ T).card) (le_card_sdiff _ _)
  let g := fun q : ℕ => Ico q (q+10)
  have out (q) (_ : q ∈ V) : (g q).card ≤ 10 := by
    unfold g
    rw [Nat.card_Ico]; omega
  obtain ⟨I,subI,ci,thinI⟩ := thin g out size
  refine ⟨I,ci,?_,?_⟩
  · intro q hq t ht lt
    exact le_of_not_gt fun h => thinI q hq t ht lt.ne (mem_Ico.mpr ⟨lt.le,h⟩)
  · intro q hq
    obtain ⟨b,skip⟩ := mem_sdiff.mp (subI hq)
    have nf : ¬ Ico (q*p) ((q+1)*p) ⊆ M :=
      fun ha => skip (mem_union_left _ (mem_filter.mpr ⟨b,ha⟩))
    have nt : q ∉ T := fun h => skip (mem_union_right _ h)
    obtain ⟨x,hx,eq⟩ := mem_image.mp b
    have lo : 5 ≤ q := le_of_not_gt fun h =>
      nt (mem_union_left _ (mem_range.mpr h))
    have le : q ≤ N/p := eq ▸ Nat.div_le_div_right (mem_range.mp (sub hx)).le
    have hi : (q+5)*p ≤ N := by
      apply (Nat.le_div_iff_mul_le hp).mp
      by_contra no
      exact nt (mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩))
    have inner : x ∈ Ico (q*p) ((q+1)*p) :=
      mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hp).mp eq.ge,(Nat.div_lt_iff_lt_mul hp).mp (by omega)⟩
    obtain ⟨i,h1,h2,h3⟩ := change_inside ⟨x,inner,hx⟩ nf
    exact ⟨i,lo,hi,h1,h2,h3⟩

end ProperList
end

section
namespace ProperList
open Finset

variable {p q r m N i : ℕ} {Z I M : Finset ℕ}

def prior (p q : ℕ) := Ico ((q-5)*p) ((q-1)*p)
def later (p q : ℕ) := Ico ((q+1)*p) ((q+5)*p)
def sectionOf (p q : ℕ) := Ico ((q-5)*p) ((q+5)*p)

lemma prior_sub : prior p q ⊆ sectionOf p q := by
  intro x hx
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  exact mem_Ico.mpr ⟨a,b.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

lemma later_sub : later p q ⊆ sectionOf p q := by
  intro x hx
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  exact mem_Ico.mpr ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) a,b⟩

lemma section_order {x y : ℕ} (lt : q+10 ≤ r) (hx : x ∈ sectionOf p q)
    (hy : y ∈ sectionOf p r) : x < y :=
  (mem_Ico.mp hx).2.trans_le ((Nat.mul_le_mul_right p
    (by omega : q+5 ≤ r-5)).trans (mem_Ico.mp hy).1)

lemma Turn.inside (t : Turn M p N q i) (hp : 0 < p) :
    0 < i ∧ i+1 < N ∧
    (∀ a ∈ prior p q, a < i-1) ∧ (∀ b ∈ later p q, i+1 < b) := by
  obtain ⟨lo,hi,l,h,_⟩ := t
  have a : (q-1)*p + p = q*p := by rw [← Nat.succ_mul,show (q-1).succ=q by omega]
  have b := Nat.mul_le_mul_right p (by omega : q+1 ≤ q+5)
  refine ⟨by omega,by omega,?_,?_⟩
  · intro x hx
    have := (mem_Ico.mp hx).2
    omega
  · exact fun _ hx => h.trans_le (mem_Ico.mp hx).1

private lemma filled {F : Finset ℕ} (ap : Apart I) (low : ∀ q ∈ I, 5 ≤ q)
    (blocked : ∀ q ∈ I, prior p q ⊆ F ∨ later p q ⊆ F) :
    I.card*(4*p) ≤ F.card := by
  classical
  let offset := fun q => if prior p q ⊆ F then q-5 else q+1
  have good (q) (hq : q ∈ I) (j) (hj : j < 4*p) :
      offset q * p+j ∈ sectionOf p q ∧ offset q * p+j ∈ F := by
    have lo := low q hq
    unfold offset
    split
    · rename_i h
      have eq : (q-5)*p+4*p = (q-1)*p := by rw [← Nat.add_mul,show q-5+4=q-1 by omega]
      have mem : (q-5)*p+j ∈ prior p q := mem_Ico.mpr ⟨Nat.le_add_right _ _,by omega⟩
      exact ⟨prior_sub mem,h mem⟩
    · rename_i h
      have eq : (q+1)*p+4*p = (q+5)*p := by rw [← Nat.add_mul]
      have mem : (q+1)*p+j ∈ later p q := mem_Ico.mpr ⟨Nat.le_add_right _ _,by omega⟩
      exact ⟨later_sub mem,(blocked q hq).resolve_left h mem⟩
  rw [← card_range (4*p),← card_product]
  refine card_le_card_of_injOn (fun z : ℕ × ℕ => offset z.1*p+z.2) ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact (good a ha b (mem_range.mp hb)).2
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' eq
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hc,hd⟩ := mem_product.mp h'
    have x := (good a ha b (mem_range.mp hb)).1
    have y := (good c hc d (mem_range.mp hd)).1
    rcases lt_trichotomy a c with lt|rfl|lt
    · exact ((section_order (ap _ ha _ hc lt) x y).ne eq).elim
    · exact Prod.ext rfl (Nat.add_left_cancel eq)
    · exact ((section_order (ap _ hc _ ha lt) y x).ne eq.symm).elim

theorem free_places (hp : 0 < p) (ic : I.card = 4*m) (ap : Apart I)
    (low : ∀ q ∈ I, 5 ≤ q) (mass : Z.card ≤ 12*m*p) :
    ∃ T ⊆ I, T.card = m ∧
      ∀ q ∈ T, ∃ a ∈ prior p q, a ∉ Z ∧ ∃ b ∈ later p q, b ∉ Z := by
  classical
  let F := I.filter fun q => prior p q ⊆ Z ∨ later p q ⊆ Z
  have sub : F ⊆ I := filter_subset _ _
  have lim := filled (p := p) (F := Z) (I := F)
    (fun q h r g => ap q (sub h) r (sub g)) (fun q h => low q (sub h))
    (fun _ h => (mem_filter.mp h).2)
  have le : F.card ≤ 3*m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 4) hp)
    rw [show 3*m*(4*p) = 12*m*p by ring]
    exact lim.trans mass
  have space : m ≤ (I \ F).card := le_trans (by omega : m ≤ I.card - F.card)
    (le_card_sdiff _ _)
  obtain ⟨T,_,ts,tc⟩ := exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le _) space
  refine ⟨T,ts.trans sdiff_subset,tc,fun q hq => ?_⟩
  obtain ⟨inI,out⟩ := mem_sdiff.mp (ts hq)
  have deny : ¬ (prior p q ⊆ Z ∨ later p q ⊆ Z) :=
    fun a => out (mem_filter.mpr ⟨inI,a⟩)
  obtain ⟨a,b⟩ := not_or.mp deny
  obtain ⟨x,hx,fx⟩ := not_subset.mp a
  exact ⟨x,hx,fx,not_subset.mp b⟩

end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

structure Triple (X : Type*) where
  x : X
  y : X
  z : X

structure Rail (X : Type*) extends Triple X where
  a : X
  b : X

structure Slides {X : Type*} [LinearOrder X] (S K F : Finset X) (I : Finset ℕ)
    (g : ℕ → Rail X) : Prop where
  sub : K ⊆ S
  fixedRows : F ⊆ K
  left : ∀ i ∈ I, (g i).a ∈ K ∧ (g i).a ∉ F
  right : ∀ i ∈ I, (g i).b ∈ K ∧ (g i).b ∉ F
  inside : ∀ i ∈ I, (g i).a < (g i).x ∧ (g i).z < (g i).b
  rows : ∀ i ∈ I, Next S (g i).x (g i).y ∧ Next S (g i).y (g i).z
  stored : ∀ i ∈ I, (g i).x ∈ F ∧ (g i).y ∈ F ∧ (g i).z ∈ F
  order : ∀ i ∈ I, ∀ j ∈ I, i < j → (g i).b < (g j).a

variable {X H J : Type*} [LinearOrder X] {S K F W : Finset X}
  {I R T : Finset ℕ} {g : ℕ → Rail X} {i k n m : ℕ}

def del (g : ℕ → Rail X) (R : Finset ℕ) (i : ℕ) :=
  if i ∈ R then (g i).a else (g i).b

def slid (K : Finset X) (I : Finset ℕ) (g : ℕ → Rail X) (R : Finset ℕ) :=
  K \ I.image (del g R)

namespace Slides

variable (s : Slides S K F I g)
include s

lemma ab (hi : i ∈ I) : (g i).a < (g i).b :=
  ((s.inside _ hi).1.trans ((s.rows _ hi).1.lt.trans (s.rows _ hi).2.lt)).trans
    (s.inside _ hi).2

lemma span (R : Finset ℕ) (hi : i ∈ I) :
    (g i).a ≤ del g R i ∧ del g R i ≤ (g i).b := by
  unfold del
  split
  · exact ⟨le_rfl,(s.ab hi).le⟩
  · exact ⟨(s.ab hi).le,le_rfl⟩

lemma inc (R : Finset ℕ) : StrictMonoOn (del g R) ↑I := by
  intro a ha b hb h
  exact lt_of_le_of_lt (s.span R ha).2 ((s.order a ha b hb h).trans_le (s.span R hb).1)

lemma membership (R : Finset ℕ) (hi : i ∈ I) : del g R i ∈ K ∧ del g R i ∉ F := by
  unfold del
  split
  · exact s.left i hi
  · exact s.right i hi

lemma deleted (R : Finset ℕ) : I.image (del g R) ⊆ K := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (s.membership R hj).1

lemma remains (R : Finset ℕ) : F ⊆ slid K I g R := by
  intro x hx
  apply mem_sdiff.mpr
  refine ⟨s.fixedRows hx,?_⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact (s.membership R hj).2 hx

lemma size (R : Finset ℕ) (room : K.card = n+I.card) :
    (slid K I g R).card = n := by
  have a := card_sdiff_add_card_eq_card (s.deleted R)
  rw [card_image_of_injOn (s.inc R).injOn,room] at a
  exact Nat.add_right_cancel a

lemma shift (R : Finset ℕ) (hi : i ∈ I) {u : X} (l : (g i).a < u) (h : u < (g i).b) :
    pos (slid K I g R) u + pos I i + (if i ∈ R then 1 else 0) = pos K u := by
  let E := I.image (del g R)
  have sub : E.filter (· < u) ⊆ K.filter (· < u) := filter_subset_filter _ (s.deleted R)
  have eq : (K.filter (· < u)) \ (E.filter (· < u)) = (slid K I g R).filter (· < u) := by
    ext y
    simp only [slid,E,mem_sdiff,mem_filter]
    tauto
  have count := card_sdiff_add_card_eq_card sub
  rw [eq] at count
  have f (j) (hj : j ∈ I) :
      del g R j < u ↔ j < i ∨ (j = i ∧ i ∈ R) := by
    rcases lt_trichotomy j i with a|rfl|a
    · exact iff_of_true (lt_of_le_of_lt (s.span R hj).2
        ((s.order _ hj _ hi a).trans l)) (Or.inl a)
    · by_cases e : j ∈ R
      · simp [del,e,l]
      · simp [del,e,not_lt_of_gt h]
    · have lt : u < del g R j := h.trans ((s.order _ hi _ hj a).trans_le (s.span R hj).1)
      exact iff_of_false (not_lt_of_gt lt)
        (fun r => r.elim (not_lt_of_gt a) (fun v => a.ne' v.1))
  have filt : E.filter (· < u) =
      (I.filter (fun j => j < i ∨ (j = i ∧ i ∈ R))).image (del g R) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hE,lt⟩ := mem_filter.mp hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hE
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(f _ hj).mp lt⟩,rfl⟩
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_image_of_mem _ a,(f _ a).mpr b⟩
  rw [filt,card_image_of_injOn ((s.inc R).injOn.mono fun _ hx => (mem_filter.mp hx).1)] at count
  have num : (I.filter fun j => j < i ∨ (j = i ∧ i ∈ R)).card =
      pos I i + (if i ∈ R then 1 else 0) := by
    by_cases e : i ∈ R
    · have add : (I.filter fun j => j < i ∨ (j = i ∧ i ∈ R)) =
          insert i (I.filter (· < i)) := by
        ext j
        by_cases v : j = i
        · subst j; simp [e,hi]
        simp [v]
      rw [add,card_insert_of_notMem (by simp),ite_eq_left e]
      rfl
    · simp [e,pos]
  rw [num] at count
  rw [Nat.add_assoc]
  exact count

lemma aligned (hi : i ∈ I) (r : i ∉ R) (t : i ∈ T) :
    pos (slid K I g R) (g i).x = pos (slid K I g T) (g i).y ∧
    pos (slid K I g R) (g i).y = pos (slid K I g T) (g i).z := by
  obtain ⟨a,b⟩ := s.inside i hi
  obtain ⟨x,y⟩ := s.rows i hi
  obtain ⟨xf,yf,zf⟩ := s.stored i hi
  have xk := (x.restrict s.sub (s.fixedRows xf) (s.fixedRows yf)).index
  have yk := (y.restrict s.sub (s.fixedRows yf) (s.fixedRows zf)).index
  have sr := s.shift R hi a (x.lt.trans (y.lt.trans b))
  have sr' := s.shift R hi (a.trans x.lt) (y.lt.trans b)
  have st := s.shift T hi (a.trans x.lt) (y.lt.trans b)
  have st' := s.shift T hi (a.trans (x.lt.trans y.lt)) b
  simp only [r,t,ite_false,ite_true] at sr sr' st st'
  omega

end Slides
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

namespace Problem
variable {X H J : Type*} [LinearOrder X] {S K B F W : Finset X}
  {I R T : Finset ℕ} {g : ℕ → Rail X} {i k n m : ℕ} (D : Problem X H J)

def toggle (S F : Finset X) (k : ℕ) (t : Triple X) : Prop :=
  ∀ U V, F ⊆ U → U ⊆ S → F ⊆ V → V ⊆ S →
    ¬ (D.sep U k t.x t.y ↔ D.sep V k t.y t.z)

omit [LinearOrder X] in
lemma toggle_up {t : Triple X} (ht : D.toggle S B k t) (sub : B ⊆ F) :
    D.toggle S F k t :=
  fun U V hu us hv vs => ht U V (sub.trans hu) us (sub.trans hv) vs

lemma different (s : Slides S K F I g) (hi : i ∈ I)
    (turn : D.toggle S F k (g i).toTriple) (nr : i ∉ R) (mt : i ∈ T)
    (hr : (slid K I g R).card = n) (ht : (slid K I g T).card = n) :
    D.profile k (row (slid K I g R) hr) ≠ D.profile k (row (slid K I g T) ht) := by
  intro eq
  obtain ⟨x,y,z⟩ := s.stored i hi
  obtain ⟨a,b⟩ := s.aligned hi nr mt
  have u := s.remains R
  have v := s.remains T
  exact turn _ _ u (sdiff_subset.trans s.sub) v (sdiff_subset.trans s.sub)
    (D.same_sep hr ht eq (u x) (u y) (v y) (v z) a b)

theorem slide_ample (s : Slides S K F I g) (turn : ∀ i ∈ I, D.toggle S F k (g i).toTriple)
    (ic : I.card = m) (hw : W ⊆ F) (room : K.card = n+m) : D.ample K W n k m := by
  classical
  have eq (R : Finset ℕ) := s.size R (n := n) (ic.symm ▸ room)
  let t := fun R => D.profile k (row (slid K I g R) (eq R))
  have inj : Set.InjOn t ↑I.powerset := by
    intro R hr T ht same
    have rs := mem_powerset.mp hr
    have ts := mem_powerset.mp ht
    ext i
    exact ⟨fun a => Classical.byContradiction fun b =>
      D.different s (rs a) (turn i (rs a)) b a (eq T) (eq R) same.symm,
      fun a => Classical.byContradiction fun b =>
      D.different s (ts a) (turn i (ts a)) b a (eq R) (eq T) same⟩
  refine ⟨I.powerset.image t,?_,?_⟩
  · rw [card_image_of_injOn inj,card_powerset,ic]
  · intro z hz
    obtain ⟨R,_,rfl⟩ := mem_image.mp hz
    exact ⟨_,sdiff_subset,hw.trans (s.remains R),eq R,rfl⟩

lemma switches_ample {E : Finset (X × X)} (sw : Switches K B E)
    (rev : D.reveals B E k) (size : B.card = n) (em : E.card = m)
    (fw : fixedKey B E W) : D.ample K W n k m := by
  refine ⟨family (D.both E size k),by rw [← em]; exact D.many_profiles sw rev size,?_⟩
  intro t ht
  obtain ⟨v,rfl⟩ := family_mem.mp ht
  obtain ⟨U,sub,hu,rows⟩ := board_order sw size v
  refine ⟨U,sub,?_,hu,?_⟩
  · intro x hx
    let i := addr size x (fw.1 hx)
    have h : row U hu i = x := (rows i).trans (board_fixed size fw x hx (v i))
    exact h ▸ (row_spec hu i).1
  · rw [funext rows,D.both_project]

theorem many_edges (hw : W ⊆ S) (small : W.card ≤ k)
    (many : (4*k+9)*m + 2*k ≤ (D.edges S k).card)
    (space : k+(k+1)*m ≤ n) (room : n+m ≤ S.card) :
    ∃ K ⊆ S, K.card = n+m ∧ D.ample K W n k m := by
  obtain ⟨B,E,sw,size,em,fw,rev⟩ := D.separate hw small many space room
  let K := B ∪ E.image Prod.snd
  have ks : K ⊆ S := by
    refine union_subset sw.sub ?_
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (sw.next e he).right
  have le : K.card ≤ n+m := (card_union_le _ _).trans
    (Nat.add_le_add size.le (card_image_le.trans em.le))
  obtain ⟨T,sub,st,tc⟩ := exists_subsuperset_card_eq ks le room
  have bt : B ⊆ T := subset_union_left.trans sub
  refine ⟨T,st,tc,D.switches_ample ⟨bt,?_,sw.left,sw.right⟩ rev size em fw⟩
  exact fun e he => (sw.next e he).restrict st (bt (sw.left e he))
    (sub (mem_union_right _ (mem_image_of_mem _ he)))

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section
namespace Problem

variable {X H J : Type*} [LinearOrder X] (D : Problem X H J)
  {S F U : Finset X} {k q r i : ℕ} {x y z : X}

omit [LinearOrder X] in
lemma keep_sep (h : D.sep S k x y) :
    ∃ A ⊆ S, A.card ≤ k ∧ ∀ U, A ⊆ U → D.sep U k x y := by
  obtain ⟨A,sub,sz,w⟩ := h
  exact ⟨A,sub,sz,fun _ a => ⟨A,a,sz,w⟩⟩

omit [LinearOrder X] in
lemma keep_toggle (t : Triple X) (h : ¬ (D.sep S k t.x t.y ↔ D.sep S k t.y t.z)) :
    ∃ A ⊆ S, A.card ≤ k ∧ D.toggle S A k t := by
  by_cases a : D.sep S k t.x t.y
  · obtain ⟨A,sub,sz,ok⟩ := D.keep_sep a
    refine ⟨A,sub,sz,fun U V hu _ _ vs eq => ?_⟩
    exact h (iff_of_true a (D.sep_up (eq.mp (ok U hu)) vs))
  · have b : D.sep S k t.y t.z := Classical.byContradiction fun no => h (iff_of_false a no)
    obtain ⟨A,sub,sz,ok⟩ := D.keep_sep b
    refine ⟨A,sub,sz,fun U V _ us hv _ eq => ?_⟩
    exact a (D.sep_up (eq.mpr (ok V hv)) us)

structure Pivot (S : Finset X) (k q : ℕ) (t : Triple X) (F : Finset X) : Prop where
  sub : F ⊆ S
  size : F.card ≤ k+3
  stored : t.x ∈ F ∧ t.y ∈ F ∧ t.z ∈ F
  next : Next S t.x t.y ∧ Next S t.y t.z
  turn : Turn (D.ends S k) (k+1) S.card q (pos S t.y)
  diff : D.toggle S F k t

theorem make_pivot (h : Turn (D.ends S k) (k+1) S.card q i) :
    ∃ t F, D.Pivot S k q t F := by
  obtain ⟨lo,hi,_,_⟩ := h.inside (Nat.succ_pos _)
  obtain ⟨y,hy,ey⟩ := exists_pos (show i < S.card by omega)
  obtain ⟨z,hz,ez⟩ := exists_pos hi
  obtain ⟨x,hx⟩ := prev_of_pos hy (by omega)
  have hyz : Next S y z := ⟨hy,hz,by omega⟩
  have ne : ¬ (D.sep S k x y ↔ D.sep S k y z) := by
    rw [← D.end_iff hx,← D.end_iff hyz,ey,ez]
    exact h.2.2.2.2
  obtain ⟨A,ha,small,toggle⟩ := D.keep_toggle (S := S) (k := k) ⟨x,y,z⟩ ne
  let Z := insert x (insert y (insert z A))
  refine ⟨⟨x,y,z⟩,Z,⟨insert_subset hx.left (insert_subset hy (insert_subset hz ha)),?_,
    ?_,⟨hx,hyz⟩,?_,D.toggle_up toggle ?_⟩⟩
  · have := card_insert_le x (insert y (insert z A))
    have := card_insert_le y (insert z A)
    have := card_insert_le z A
    unfold Z
    omega
  · simp [Z]
  · simpa only [ey] using h
  · exact fun _ hg => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hg))

variable {t : Triple X}

lemma make_rail (pv : D.Pivot S k q t U)
    (blank : ∃ a ∈ prior (k+1) q, a ∉ F.image (pos S) ∧
      ∃ b ∈ later (k+1) q, b ∉ F.image (pos S)) :
    ∃ g : Rail X, g.toTriple = t ∧ g.a ∈ S ∧ g.b ∈ S ∧ g.a ∉ F ∧ g.b ∉ F ∧
      g.a < t.x ∧ t.z < g.b ∧ pos S g.a ∈ sectionOf (k+1) q ∧
      pos S g.b ∈ sectionOf (k+1) q := by
  obtain ⟨a,ha,na,b,hb,nb⟩ := blank
  have hi := pv.turn.2.1
  obtain ⟨x,hx,ex⟩ := exists_pos ((mem_Ico.mp (prior_sub ha)).2.trans_le hi)
  obtain ⟨y,hy,ey⟩ := exists_pos ((mem_Ico.mp (later_sub hb)).2.trans_le hi)
  obtain ⟨_,_,lo,up⟩ := pv.turn.inside (Nat.succ_pos _)
  refine ⟨⟨t,x,y⟩,rfl,hx,hy,fun h => na (mem_image.mpr ⟨x,h,ex⟩),
    fun h => nb (mem_image.mpr ⟨y,h,ey⟩),?_,?_,?_,?_⟩
  · apply (pos_lt_iff hx pv.next.1.left).mp
    have := lo a ha
    have := pv.next.1.index
    omega
  · apply (pos_lt_iff pv.next.2.right hy).mp
    rw [pv.next.2.index,ey]
    exact up b hb
  · exact ex.symm ▸ prior_sub ha
  · exact ey.symm ▸ later_sub hb

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section
namespace Problem

variable {X H J : Type*} [LinearOrder X] (D : Problem X H J)
  {S W F : Finset X} {k m n : ℕ} {I : Finset ℕ}

theorem from_pivots (t : ℕ → Triple X) (u : ℕ → Finset X)
    (pv : ∀ q ∈ I, D.Pivot S k q (t q) (u q))
    (hm : 0 < m) (ic : I.card = 4*m) (ap : Apart I)
    (hw : W ⊆ S) (small : W.card ≤ k)
    (budget : 12*m*(k+1)+2*m ≤ n+m) (room : n+m ≤ S.card) :
    ∃ K ⊆ S, K.card = n+m ∧ D.ample K W n k m := by
  classical
  let F := W ∪ I.biUnion u
  have wf : W ⊆ F := subset_union_left
  have uf (q) (hq : q ∈ I) : u q ⊆ F :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨q,hq,h⟩)
  have fs : F ⊆ S := by
    apply union_subset hw
    intro x hx
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hx
    exact (pv q hq).sub h
  have mass : F.card ≤ 12*m*(k+1) := by
    have sum := card_biUnion_le_card_mul I u (k+3) (fun i hi => (pv i hi).size)
    apply (card_union_le _ _).trans
    rw [ic] at sum
    nlinarith only [sum,small,Nat.le_mul_of_pos_left k hm,Nat.zero_le k]
  have lo (q) (hq : q ∈ I) := (pv q hq).turn.1
  have lim : (F.image (pos S)).card ≤ 12*m*(k+1) := card_image_le.trans mass
  obtain ⟨T,ti,tc,blank⟩ := free_places (Nat.succ_pos k) ic ap lo lim
  have make (q) (hq : q ∈ T) := D.make_rail (pv q (ti hq)) (blank q hq)
  have nt : Nonempty (Rail X) := ⟨⟨t 0,(t 0).x,(t 0).z⟩⟩
  choose! g eg ls rs ln rn xl zr lp rp using make
  let L := T.image fun q => (g q).a
  let R := T.image fun q => (g q).b
  have ss : F ∪ L ∪ R ⊆ S := by
    refine union_subset (union_subset fs ?_) ?_
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact ls q hq
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact rs q hq
  have sl : (F ∪ L ∪ R).card ≤ n+m := by
    have l : L.card ≤ T.card := card_image_le
    have r : R.card ≤ T.card := card_image_le
    have := card_union_le F L
    apply (card_union_le _ _).trans
    omega
  obtain ⟨K,stored,ks,sz⟩ := exists_subsuperset_card_eq ss sl room
  have piv (q) (hq : q ∈ T) : D.Pivot S k q (g q).toTriple (u q) := by
    rw [eg q hq]
    exact pv q (ti hq)
  have slide : Slides S K F T g := by
    refine ⟨ks,fun _ h => stored (mem_union_left _ (mem_union_left _ h)),?_,?_,?_,?_,?_,?_⟩
    · exact fun q hq => ⟨stored (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hq))),
        ln q hq⟩
    · exact fun q hq => ⟨stored (mem_union_right _ (mem_image_of_mem _ hq)),rn q hq⟩
    · intro q hq
      have b := And.intro (xl q hq) (zr q hq)
      rw [← eg q hq] at b
      exact b
    · exact fun q hq => (piv q hq).next
    · intro q hq
      obtain ⟨a,b,c⟩ := (piv q hq).stored
      exact ⟨uf q (ti hq) a,uf q (ti hq) b,uf q (ti hq) c⟩
    · intro q hq r hr lt
      exact (pos_lt_iff (rs q hq) (ls r hr)).mp
        (section_order (ap q (ti hq) r (ti hr) lt) (rp q hq) (lp r hr))
  refine ⟨K,ks,sz,D.slide_ample slide ?_ tc wf sz⟩
  exact fun q hq => D.toggle_up (piv q hq).diff (uf q (ti hq))

theorem spread (hw : W ⊆ S) (small : W.card ≤ k) (hm : 0 < m)
    (few : (D.edges S k).card < (4*k+9)*m+2*k)
    (many : 128*m ≤ (D.blocks S k).card)
    (budget : 12*m*(k+1)+2*m ≤ n+m) (room : n+m ≤ S.card) :
    ∃ K ⊆ S, K.card = n+m ∧ D.ample K W n k m := by
  classical
  have mass : (D.ends S k).card ≤ 11*m*(k+1) := by
    have total : (D.ends S k).card ≤ (D.edges S k).card :=
      card_image_le.trans card_image_le
    nlinarith only [total,few,Nat.le_mul_of_pos_left k hm,Nat.zero_le k,hm]
  obtain ⟨I,ic,ap,turn⟩ := mixed_blocks (Nat.succ_pos k) hm D.ends_range mass many
  have make (q) (hq : q ∈ I) : ∃ t u, D.Pivot S k q t u := by
    obtain ⟨i,h⟩ := turn q hq
    exact D.make_pivot h
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < S.card by omega)
  have nt : Nonempty (Triple X) := ⟨⟨x,x,x⟩⟩
  choose! t u pv using make
  exact D.from_pivots t u pv hm ic ap hw small budget room

end Problem
end
end ProperList
end

section
namespace ProperList
open Finset
noncomputable section

def ceiling (k m : ℕ) := (256*m+k+2+2*(k+1))*(k+1)
def message (k m : ℕ) := ceiling k m + 1
def total (k m : ℕ) := message k m + m

namespace Problem
variable {X H J : Type*} (D : Problem X H J) [Fintype J] [Nonempty J] {k m l : ℕ}

omit [Fintype J] [Nonempty J] in
private lemma abundant [LinearOrder X] {W S : Finset X} (hw : W ⊆ S) (small : W.card ≤ k)
    (hm : 0 < m) (many : 128*m ≤ (D.blocks S k).card) (room : total k m ≤ S.card) :
    ∃ K ⊆ S, K.card = total k m ∧ D.ample K W (message k m) k m := by
  by_cases high : (4*k+9)*m + 2*k ≤ (D.edges S k).card
  · apply D.many_edges hw small high _ room
    unfold message ceiling
    nlinarith only [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (m*k),hm]
  · apply D.spread hw small hm (lt_of_not_ge high) many _ room
    unfold message ceiling
    nlinarith only [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (m*k),hm]

theorem shorter (hm : 0 < m)
    (pa : paints (message k m) (total k m) k (Fintype.card J) l)
    (st : stores (message k m) (total k m) k (Fintype.card J) l m) :
    ∃ L, D.Compress k (total k m) L := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  obtain ⟨paint,rich⟩ := colour_fibres pa
  obtain ⟨L,hl⟩ := D.choose_decoder k _ (D.first_sound paint)
  refine ⟨L,fun U => (hl U).2.2,fun U => (hl U).2.1,?_⟩
  intro S hs
  by_cases all : S.card ≤ total k m
  · exact ⟨S,Subset.rfl,all,(hl S).2.1 hs,(hl S).2.2
      (by obtain ⟨z,_,hz⟩ := hs; exact ⟨z,hz⟩)⟩
  obtain ⟨_,⟨W,hw,small,j,rfl⟩,ok⟩ := hs
  have room : total k m ≤ S.card := le_of_not_ge all
  by_cases many : 128*m ≤ (D.blocks S k).card
  · obtain ⟨K,hk,size,ample⟩ := D.abundant hw small hm many room
    obtain ⟨U,u,eq,hit⟩ := D.ample_action size ample small j st paint rich
    have hu := u.trans hk
    have valid : D.firstChoice paint U (D.pick W j) := by
      rw [firstChoice,dite_eq_left eq]
      exact ⟨hit.symm,fun x hx => ok x (hu hx)⟩
    have chosen := (hl U).1 ⟨_,valid⟩
    have offer := (D.first_sound paint U _ chosen).2
    rw [firstChoice,dite_eq_left eq] at chosen
    refine ⟨U,hu,by rw [eq]; exact Nat.le_add_right _ _,offer,?_⟩
    rwa [chosen.1,hit]
  · have lo : ceiling k m ≤ S.card := by unfold total message at room; omega
    have space : ((D.blocks S k).card*2+k+2+2*(k+1))*(k+1) ≤ ceiling k m :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨U,hu,le,⟨z,hz⟩,safe⟩ := D.short_blocks hw small j ok space lo
    have ne : U.card ≠ message k m := by unfold message; omega
    have valid : D.firstChoice paint U z := by rwa [firstChoice,dite_eq_right ne]
    have chosen := (hl U).1 ⟨_,valid⟩
    rw [firstChoice,dite_eq_right ne] at chosen
    exact ⟨U,hu,by unfold total message; omega,D.preferred_offer chosen,safe _ chosen⟩

end Problem
end
end ProperList
end

section
namespace ProperList

variable {n N k b c d p : ℕ}

lemma scale_ge (k b : ℕ) : k+1 ≤ scale k b := by
  unfold scale
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

lemma total_size (hd : k+1 ≤ d) : total k (80*d)+1 ≤ 20600*(k+1)*d := by
  unfold total message ceiling
  nlinarith only [hd,Nat.mul_le_mul_right k hd,Nat.zero_le k,Nat.zero_le (k*d)]

lemma narrow_cost (hu : N+1 ≤ 2^15*(k+1)*scale k b) :
    (N+1)^(k+1) ≤ 2^(18*scale k b) := by
  let p := k+1
  let q := Nat.log 2 p + 1
  let d := scale k b
  have hp : 0 < p := Nat.succ_pos _
  have hq : p ≤ 2^q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have pd : p ≤ d := scale_ge k b
  have qd : q*p ≤ d := by rw [Nat.mul_comm]; exact Nat.le_add_left _ _
  calc
    _ ≤ (2^15 * 2^q * d)^p := Nat.pow_le_pow_left
      (hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq))) _
    _ = 2^((15+q)*p)*d^p := by rw [mul_pow,← pow_add,pow_mul]
    _ ≤ 2^((15+q)*p) * 2^(q*p+d) := Nat.mul_le_mul_left _ (easy_exponent hp hq)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith only [pd,qd])

lemma fibre_cost (hn : n ≤ N) (hd : 0 < d)
    (bound : (N+1)^(k+1)*c ≤ 2^(19*d)) :
    paints n N k c (40*d) ∧ stores n N k c (40*d) (80*d) := by
  have le : letters n k c ≤ letters N k c :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)
  have whole : (N+1)*letters N k c ≤ 2^(19*d) := by
    rw [pow_succ] at bound
    unfold letters
    rwa [← mul_assoc,Nat.mul_comm (N+1)]
  have col : letters N k c ≤ 2^(19*d) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans whole
  have loc := le.trans col
  have rows : N*letters N k c ≤ 2^(19*d) :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans whole
  constructor
  · have t : N*letters N k c + letters n k c + letters N k c + letters n k c ≤
        2^(2+19*d) := by
      rw [pow_add]
      change _ ≤ 4*2^(19*d)
      omega
    unfold paints
    apply (Nat.mul_le_mul loc t).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold stores
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul loc col)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma enough_for_shifts (k : ℕ) (hc : c ≤ 2^b) :
    paints (message k (80*scale k b)) (total k (80*scale k b)) k c (40*scale k b) ∧
    stores (message k (80*scale k b)) (total k (80*scale k b)) k c (40*scale k b) (80*scale k b) := by
  have maxrows := total_size (scale_ge k b)
  have cost := narrow_cost (maxrows.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 20600 ≤ 2^15))))
  apply fibre_cost (Nat.le_add_right _ _) (scale_pos k b)
  apply (Nat.mul_le_mul cost hc).trans
  rw [← pow_add]
  have h : b ≤ scale k b := Nat.le_add_right _ _
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Problem

theorem remove_side_information_short {X H J : Type*} (D : Problem X H J)
    [Fintype J] [Nonempty J] (k : ℕ) (cards : Fintype.card J ≤ 2^b) :
    ∃ L, D.Compress k (20600*(k+1)*scale k b) L := by
  obtain ⟨pa,st⟩ := enough_for_shifts k cards
  obtain ⟨L,h⟩ := D.shorter (Nat.mul_pos (by decide) (scale_pos k b)) pa st
  refine ⟨L,h.consistent,h.from_list,fun S hs => ?_⟩
  obtain ⟨U,sub,le,ok⟩ := h.success S hs
  exact ⟨U,sub,le.trans ((Nat.le_succ _).trans (total_size (scale_ge k b))),ok⟩

end Problem
end ProperList
end

section
namespace SignaturePool
open Finset

lemma ratio_lower {w n k : ℕ} (hw : 1 ≤ w) (le : w*k ≤ n) : w^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at le
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (w^k)]
      exact Nat.mul_le_mul (by rw [Nat.mul_succ]; exact le) (ih (by omega))

private lemma gap (x m : ℕ) :
    (x+1)^(m+1) ≤ (x+1)*x^m+m*(x+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = x*(x+1)^(m+1)+(x+1)^(m+1) := by rw [pow_succ _ (m+1)]; ring
      _ ≤ x*((x+1)*x^m+m*(x+1)^m)+(x+1)^(m+1) := by gcongr
      _ = (x+1)*x^(m+1)+(m+1)*(x+1)^(m+1)-m*(x+1)^m := by
        apply Eq.symm
        apply Nat.sub_eq_of_eq_add
        ring
      _ ≤ _ := Nat.sub_le _ _

lemma factor_two (d : ℕ) : (2*d+1)^d ≤ 2*(2*d)^d := by
  have l := gap (2*d) d
  rw [pow_succ] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  change (d+1)*_ ≤ (d+1)*_
  nlinarith only [l,Nat.zero_le ((2*d)^d)]

lemma ratio_upper {d n r : ℕ} (hd : 0 < d) (le : n ≤ d*r) :
    n.choose r ≤ (4*d)^r := by
  refine (Nat.choose_le_choose r le).trans ?_
  have lo : r ≤ d*r := by nlinarith
  have term : (2*d)^(d*r-r)*(d*r).choose r ≤ (1+2*d)^(d*r) := by
    rw [add_pow]
    have h := single_le_sum (s := range (d*r+1))
      (f := fun m => (1:ℕ)^m*(2*d)^(d*r-m)*↑((d*r).choose m))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le lo))
    simpa only [one_pow,one_mul,Nat.cast_id] using h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d*r-r) (show 0 < 2*d by omega))
  apply term.trans
  rw [add_comm 1,pow_mul]
  apply (Nat.pow_le_pow_left (factor_two d) r).trans
  rw [mul_pow,← pow_mul,show 4*d = 2*(2*d) by ring,mul_pow 2 (2*d) r,
    ← mul_assoc, mul_comm ((2*d)^(d*r-r)) (2^r),mul_assoc,
    ← pow_add,Nat.sub_add_cancel lo]

end SignaturePool
end

section
namespace Guarded
open Finset ProperList
noncomputable section

abbrev Addr (n k : ℕ) := {s : Finset (Fin n) // s.card ≤ k}
abbrev Cmd (n k : ℕ) (J : Type*) := Addr n k × J
abbrev Table (n k : ℕ) (J : Type*) := Cmd n k J → Fin n → Bool

variable {n N k : ℕ} {J X H : Type*}

instance : Nonempty (Addr n k) := ⟨∅,by simp⟩

def augment (a : Addr n k) : {s : Finset (Fin n ⊕ Fin k) // s.card = k} :=
  let e := Fin.castLEEmb (show k-a.val.card ≤ k from Nat.sub_le k _)
  ⟨a.val.disjSum (univ.map e),by
    rw [card_disjSum,card_map,card_fin,Nat.add_sub_of_le a.property]⟩

lemma addresses (n k : ℕ) : Fintype.card (Addr n k) ≤ (n+k).choose k := by
  have inj : Function.Injective (augment (n:=n) (k:=k)) := by
    intro a b eq
    exact Subtype.ext (disjSum_inj.mp (congrArg Subtype.val eq)).1
  simpa only [Fintype.card_finset_len,Fintype.card_sum,Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

def cols (n k c : ℕ) := (n+k).choose k * c

lemma commands [Fintype J] (n k : ℕ) :
    Fintype.card (Cmd n k J) ≤ cols n k (Fintype.card J) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (addresses n k)

lemma tables [Fintype J] [DecidableEq J] (n k : ℕ) :
    Fintype.card (Table n k J) ≤ 2^(n*cols n k (Fintype.card J)) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (commands n k))

def send (f : Fin n → Fin N) (a : Cmd n k J) : Cmd N k J :=
  (⟨a.1.val.image f,card_image_le.trans a.1.property⟩,a.2)

def crop (P : Table N k J) (f : Fin n → Fin N) : Table n k J :=
  fun a i => P (send f a) (f i)

variable [LinearOrder X] (D : Problem X H J) {K U W : Finset X}

def take (g : Fin n → X) (a : Cmd n k J) : H := D.pick (a.1.val.image g) a.2

def tab (k : ℕ) (g : Fin n → X) : Table n k J :=
  fun a i => D.test (take D g a) (g i)

lemma take_send (g : Fin N → X) (f : Fin n → Fin N) (a : Cmd n k J) :
    take D g (send f a) = take D (g ∘ f) a := by
  simp only [take,send,image_image]

lemma crop_tab (k : ℕ) (g : Fin N → X) (f : Fin n → Fin N) :
    crop (tab D k g) f = tab D k (g ∘ f) := by
  funext a i
  exact congrArg (fun h => D.test h (g (f i))) (take_send D g f a)

def instruction (paint : Table n k J → Cmd n k J) (hu : U.card = n) : H :=
  take D (row U hu) (paint (tab D k (row U hu)))

lemma allowed (paint : Table n k J → Cmd n k J) (hu : U.card = n) :
    D.offer U k (instruction D paint hu) := by
  let a := paint (tab D k (row U hu))
  refine ⟨_,?_,card_image_le.trans a.1.property,a.2,rfl⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (row_spec hu i).1

def slots (hu : U.card = n) (sub : W ⊆ U) (small : W.card ≤ k) : Addr n k :=
  ⟨W.attach.image (fun x => addr hu x.val (sub x.property)),
    card_image_le.trans (by simpa only [card_attach] using small)⟩

lemma read_slots (hu : U.card = n) (sub : W ⊆ U) (small : W.card ≤ k) :
    (slots hu sub small).val.image (row U hu) = W := by
  simp only [slots,image_image,Function.comp_def,row_addr,attach_image_val]

end
end Guarded
end

section
namespace Guarded
open Finset ProperList
noncomputable section

variable {X H J : Type*} {n N k l m : ℕ}

abbrev Task (n N k : ℕ) (J : Type*) :=
  Table N k J × Cmd n k J × Cmd N k J

def options (q : Task n N k J) : Finset (Table n k J) := by
  classical
  exact (univ.filter fun f : Fin n → Fin N => StrictMono f ∧
    send f q.2.1 = q.2.2).image (crop q.1)

lemma mem_options {q : Task n N k J} {t : Table n k J} :
    t ∈ options q ↔ ∃ f : Fin n → Fin N, StrictMono f ∧
      send f q.2.1 = q.2.2 ∧ crop q.1 f = t := by
  classical
  simp only [options,mem_image,mem_filter,mem_univ,true_and,and_assoc]

def uniform (N l : ℕ) (paint : Table n k J → Cmd n k J) :=
  ∀ q : Task n N k J, 2^l ≤ (options q).card → ∀ a, ∃ t ∈ options q, paint t = a

def fitsBudget (n N k c l : ℕ) :=
  cols n k c * (N*cols N k c + cols n k c + cols N k c + cols n k c) ≤ 2^l

def enoughTables (n N k c l m : ℕ) :=
  cols n k c * cols N k c * 2^l ≤ 2^m

lemma choose_all [Fintype J] [Nonempty J] (size : fitsBudget n N k (Fintype.card J) l) :
    ∃ paint : Table n k J → Cmd n k J, uniform N l paint := by
  classical
  let b := N*cols N k (Fintype.card J)
  let a := cols n k (Fintype.card J)
  let c := cols N k (Fintype.card J)
  unfold uniform
  apply simultaneous (fun q : Task n N k J => options q) (b+a+c+a) (2^l)
  · exact (Nat.mul_le_mul_right _ (commands n k)).trans size
  · rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add,pow_add]
    apply lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.mul_le_mul (tables N k) (Nat.mul_le_mul (commands n k) (commands N k)))
      (commands n k))
    change 2^b*(a*c)*a < 2^b*2^a*2^c*2^a
    rw [← mul_assoc]
    have up : 2^b*a*c ≤ 2^b*2^a*2^c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ up)
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity))

variable [LinearOrder X] (D : Problem X H J) {U K W : Finset X}

def diverse (K W : Finset X) (n k m : ℕ) :=
  ∃ z : Finset (Table n k J), 2^m ≤ z.card ∧
    ∀ t ∈ z, ∃ U ⊆ K, W ⊆ U ∧ ∃ hu : U.card = n, tab D k (row U hu) = t

theorem recover [Fintype J] [Nonempty J]
    (hk : K.card = N) (many : diverse D K W n k m) (small : W.card ≤ k) (j : J)
    (st : enoughTables n N k (Fintype.card J) l m)
    (paint : Table n k J → Cmd n k J) (full : uniform N l paint) :
    ∃ U ⊆ K, ∃ hu : U.card = n, instruction D paint hu = D.pick W j := by
  classical
  obtain ⟨z,large,realize⟩ := many
  let R := row K hk
  let P := tab D k R
  let A := Cmd n k J × Cmd N k J
  let valid := fun a : A => take D R a.2 = D.pick W j
  let group := fun a : A => if valid a then options (P,a) else ∅
  have sub : z ⊆ univ.biUnion group := by
    intro t ht
    obtain ⟨U,us,hw,hu,rfl⟩ := realize t ht
    obtain ⟨f,hf,ef⟩ := lift_rows hk hu us
    let a : Cmd n k J := (slots hu hw small,j)
    have ok : valid (a,send f a) := by
      change take D (row K hk) (send f a) = D.pick W j
      rw [take_send,ef]
      exact congrArg (fun r => D.pick r j) (read_slots hu hw small)
    refine mem_biUnion.mpr ⟨(a,send f a),mem_univ _,?_⟩
    rw [show group (a,send f a) = _ from ite_eq_left ok]
    exact mem_options.mpr ⟨f,hf,rfl,(crop_tab D k _ f).trans (congrArg (tab D k) ef)⟩
  have rooms : Fintype.card A * 2^l ≤ z.card := by
    unfold A
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (commands n k) (commands N k))).trans
      (st.trans large)
  have pick : ∃ a : A, valid a ∧ 2^l ≤ (options (P,a)).card := by
    by_contra! low
    have lt (a : A) (_ : a ∈ (univ : Finset A)) : (group a).card < 2^l := by
      unfold group
      split
      · exact low a (by assumption)
      · rw [card_empty]
        exact Nat.pow_pos (by decide)
    have bd : (univ.biUnion group).card < Fintype.card A * 2^l := by
      apply lt_of_le_of_lt card_biUnion_le
      simpa using (sum_lt_sum_of_nonempty univ_nonempty lt)
    exact (not_lt_of_ge (rooms.trans (card_le_card sub))) bd
  obtain ⟨a,ha,big⟩ := pick
  obtain ⟨t,ht,eq⟩ := full (P,a) big a.1
  obtain ⟨f,hf,carryEq,subEq⟩ := mem_options.mp ht
  obtain ⟨U,us,hu,ef⟩ := choose_rows hk hf
  refine ⟨U,us,hu,?_⟩
  have read : paint (tab D k (row U hu)) = a.1 := by
    rw [← ef,← crop_tab]
    exact subEq.symm ▸ eq
  unfold instruction
  rw [read,← ef,← take_send,carryEq]
  exact ha

end
end Guarded
end

section
namespace Guarded
open Finset ProperList
noncomputable section

variable {X J H : Type*} [LinearOrder X] {n k : ℕ} {U V S A : Finset X}
  (D : Problem X H J)

def aligned (U V : Finset X) (x : X) :=
  x ∈ U ∧ x ∈ V ∧ pos U x = pos V x

def fixedAt (U V A : Finset X) := ∀ x ∈ A, aligned U V x

lemma fixedAt.restrict {B : Finset X} (h : fixedAt U V A) (sub : B ⊆ A) :
    fixedAt U V B := fun x hx => h x (sub hx)

lemma same_key (hu : U.card = n) (hv : V.card = n)
    (h : fixedAt U V A) (small : A.card ≤ k) :
    ∃ a : Addr n k, a.val.image (row U hu) = A ∧ a.val.image (row V hv) = A := by
  have sub : A ⊆ U := fun x hx => (h x hx).1
  refine ⟨slots hu sub small,read_slots hu sub small,?_⟩
  have he : (slots hu sub small).val =
      (slots hv (show A ⊆ V from fun x hx => (h x hx).2.1) small).val := by
    simp only [slots]
    congr 1
    funext t
    exact Fin.ext (h _ t.property).2.2
  rw [he,read_slots]

def earliest (S : Finset X) (h : H) (x : X) :=
  x ∈ S ∧ D.test h x = false ∧ ∀ z ∈ S, z < x → D.test h z = true

lemma detect (hu : U.card = n) (hv : V.card = n)
    (su : U ⊆ S) {x : X} (ux : x ∈ U) (vx : x ∈ V)
    (eq : tab D k (row U hu) = tab D k (row V hv))
    (fix : fixedAt U V A) (small : A.card ≤ k) {j : J}
    (first : earliest D S (D.pick A j) x) : pos U x ≤ pos V x := by
  obtain ⟨a,au,av⟩ := same_key hu hv fix small
  let i := addr hv x vx
  let y := row U hu i
  have msg := congrFun (congrFun eq (a,j)) i
  simp only [tab,take,au,av] at msg
  rw [show row V hv i = x from row_addr hv x vx,first.2.1] at msg
  by_contra! h
  have hy : y ∈ U := (row_spec hu i).1
  have lt : y < x := (pos_lt_iff hy ux).mp (by
    rw [show pos U y = i.val from (row_spec hu i).2]
    exact h)
  exact Bool.noConfusion (msg.symm.trans (first.2.2 y (su hy) lt))

lemma locate (hu : U.card = n) (hv : V.card = n)
    (su : U ⊆ S) (sv : V ⊆ S) {x : X} (ux : x ∈ U) (vx : x ∈ V)
    (eq : tab D k (row U hu) = tab D k (row V hv))
    (fix : fixedAt U V A) (small : A.card ≤ k) {j : J}
    (first : earliest D S (D.pick A j) x) : aligned U V x := by
  exact ⟨ux,vx,le_antisymm (detect D hu hv su ux vx eq fix small first)
    (detect D hv hu sv vx ux eq.symm
      (fun a h => ⟨(fix a h).2.1,(fix a h).1,(fix a h).2.2.symm⟩) small first)⟩

lemma choose_error (S : Finset X) (h : H) (fail : ¬D.fits S h) :
    ∃ x, earliest D S h x := by
  classical
  let B := S.filter fun x => D.test h x = false
  have ne : B.Nonempty := by
    unfold Problem.fits at fail
    push Not at fail
    obtain ⟨x,hx,bad⟩ := fail
    exact ⟨x,mem_filter.mpr ⟨hx,Bool.eq_false_iff.mpr bad⟩⟩
  refine ⟨B.min' ne,(mem_filter.mp (B.min'_mem ne)).1,
    (mem_filter.mp (B.min'_mem ne)).2,fun z hz lt => ?_⟩
  by_contra bad
  exact (not_le_of_gt lt) (B.min'_le z (mem_filter.mpr ⟨hz,Bool.eq_false_iff.mpr bad⟩))

end
end Guarded
end
