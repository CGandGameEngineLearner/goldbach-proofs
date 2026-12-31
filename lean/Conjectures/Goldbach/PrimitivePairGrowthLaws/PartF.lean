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
import Mathlib.Data.Set.Card
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Conjectures.Goldbach.PrimitivePairGrowthLaws.PartE

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber QuotaMoves.PacketSum

namespace QuotaMoves.Census

noncomputable section

variable {ι H G Q : Type} [AddCommGroup H] [AddCommGroup G] [AddCommGroup Q]
variable {A B T : Finset ι} {z : ι → ℤ × H} {p : ℤ} {d : ℕ}

theorem units (all' : ∀ b : H, ∃ i ∈ A, z i = (1,b)) {y : ℤ × H} (pos : 0 < y.1) :
    Below z A (step H) (project (1,(0:H))) y := by
  obtain ⟨i,hi,eq⟩ := all' y.2
  refine ⟨{i},singleton_subset_iff.mpr hi,?_,by rw [sum_singleton,eq]; exact pos⟩
  rw [sum_singleton,eq,← sub_eq_zero,← map_sub,(line (g := (1,(0:H))) Int.one_pos).kernel]
  exact ⟨1-y.1,by apply Prod.ext <;> simp⟩

theorem single (bal : Balance z A B (step H)) (atom : Atom z (A ∪ B))
    (full : Full z A (step H) (project (1,(0:H))))
    (all' : ∀ b : H, ∃ i ∈ A, z i = (1,b)) : B.card = 1 := by
  obtain ⟨i,hi⟩ := bal.live
  by_cases small : B ⊆ {i}
  · exact card_eq_one.mpr ⟨i,Subset.antisymm small (singleton_subset_iff.mpr hi)⟩
  obtain ⟨j,hj,ne⟩ := not_subset.mp small
  have left := need_large bal (singleton_subset_iff.mpr hi) (mem_singleton_self i)
    (show 1 ≤ -step H (z i) by have := bal.neg i hi; omega)
  have right := need_large bal (show B \ {i} ⊆ B from sdiff_subset) (mem_sdiff.mpr ⟨hj,ne⟩)
    (show 1 ≤ -step H (z j) by have := bal.neg j hj; omega)
  have sub := singleton_subset_iff.mpr hi
  have hit := (bal.split full sub).mpr ⟨units all' left,units all' right⟩
  rcases bal.atom.mp atom _ sub hit with null|same
  · exact (singleton_ne_empty _ null).elim
  exact (small same.ge).elim

variable {f : ι → G} {w : G →+ ℤ} {π : G →+ Q}

theorem high_free (bal : Balance f A B w) (atom : Atom f (A ∪ B)) (full : Full f A w π)
    (cap : Cap Q d) (hp : 0 ≤ p) (ok : ∀ i ∈ A, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (tb : T ⊆ B) (large : ∀ i ∈ T, ((d:ℤ)-1)*p ≤ -w (f i)) {j : ι} (hj : j ∈ T) :
    Avoids (fun i => -π (f i)) (T.erase j) := by
  intro t sub live zero
  apply forbid bal atom full cap hp ok tb large (sub.trans (erase_subset ..)) live hj
    (fun hit => notMem_erase _ _ (sub hit))
  exact ⟨∅,empty_subset _,by rw [sum_empty,map_zero,need,map_neg,map_sum,← sum_neg_distrib,zero]⟩

theorem maximum [Fintype Q] (bal : Balance f A B w) (atom : Atom f (A ∪ B))
    (full : Full f A w π) (cap : Cap Q d) (hp : 0 ≤ p)
    (ok : ∀ i ∈ A, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (tb : T ⊆ B) (large : ∀ i ∈ T, ((d:ℤ)-1)*p ≤ -w (f i))
    (top : Fintype.card Q ≤ T.card) :
    T.card = Fintype.card Q ∧ ∀ i ∈ A, π (f i) = 0 := by
  have pos := Fintype.card_pos (α := Q)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card by omega)
  have free := high_free bal atom full cap hp ok tb large hj
  obtain ⟨R,num,hit⟩ := distinct_sums free
  have er := card_erase_add_one hj
  have le := card_le_univ R
  have all' := eq_of_subset_of_card_le (subset_univ R) (by rw [card_univ]; omega)
  refine ⟨by omega,?_⟩
  intro i hi
  obtain ⟨t,sub,eq⟩ := hit (π (f i)) (by rw [all']; exact mem_univ _)
  rcases t.eq_empty_or_nonempty with null|live
  · rw [null,sum_empty] at eq
    exact eq.symm
  exfalso
  apply forbid bal atom full cap hp ok tb large (sub.trans (erase_subset ..)) live hj
    (fun h => notMem_erase _ _ (sub h))
  exact ⟨{i},singleton_subset_iff.mpr hi,by
    rw [sum_singleton,need,map_neg,map_sum,← sum_neg_distrib,eq]⟩

theorem top_same [Fintype Q] {a : ι → Q} (atom : Atom a B) (len : B.card = Fintype.card Q)
    (two : 2 ≤ B.card) : ∃ x : Q, (∀ i ∈ B, a i = x) ∧ ∀ y, ∃ j : ℤ, j • x = y := by
  obtain ⟨i,hi⟩ := atom.nonempty
  have er := card_erase_add_one hi
  have free : Avoids a (B.erase i) := by
    intro t sub live zero
    have eq := atom.least t (sub.trans (erase_subset ..)) live zero
    exact notMem_erase _ _ (sub (eq.symm ▸ hi))
  have eq : a i = -(∑ j ∈ B.erase i, a j) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_sum_erase _ _ hi,atom.zero]
  have many : Fintype.card Q ≤ (B.erase i).card+1 := by omega
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (B.erase i).card by omega)
  refine ⟨a i,?_,?_⟩
  · intro j hj
    by_cases same : j = i
    · rw [same]
    exact (fixed_free free many (mem_erase.mpr ⟨same,hj⟩)).trans eq.symm
  rw [eq,← fixed_free free many hk]
  exact generates free many hk

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

variable {ι H Q : Type} [AddCommGroup H] [AddCommGroup Q]
variable {g : ℤ × H} {π : ℤ × H →+ Q} {A B T : Finset ι}
variable {f : ι → ℤ × H} {p r P : ℤ} {d C : ℕ}

def Generated (H : Type) [AddCommGroup H] : Prop := ∃ a : H, ∀ b, ∃ k : ℤ, k • a = b

theorem label_generator (ax : Axis (step H) g π) (onto : Function.Surjective π)
    (one : Generated Q) : Generated H := by
  obtain ⟨q,gen⟩ := one
  obtain ⟨z,rfl⟩ := onto q
  have pos : 0 < g.1 := ax.pos
  let b := (g.1 • z-z.1 • g).2
  have eq : ((0:ℤ),b) = g.1 • z-z.1 • g := by
    apply Prod.ext
    · change 0 = g.1*z.1-z.1*g.1
      ring
    rfl
  have eval : π (0,b) = g.1 • π z := by
    rw [eq,map_sub,map_zsmul,map_zsmul,ax.vanish,smul_zero,sub_zero]
  have rel (y : ℤ × H) : ∃ j l : ℤ, j • π z = π y ∧ j*z.1-y.1 = l*g.1 := by
    obtain ⟨j,e⟩ := gen (π y)
    obtain ⟨l,el⟩ := (ax.kernel (j • z-y)).mp (by rw [map_sub,map_zsmul,e,sub_self])
    exact ⟨j,l,e,congrArg Prod.fst el⟩
  obtain ⟨k,t,_,e1⟩ := rel (1,0)
  refine ⟨b,?_⟩
  intro a
  obtain ⟨j,l,hit,e2⟩ := rel (0,a)
  have id : j = (k*l-t*j)*g.1 := by
    change k*z.1-1 = t*g.1 at e1
    change j*z.1-0 = l*g.1 at e2
    linear_combination k * e2 - j * e1
  refine ⟨k*l-t*j,?_⟩
  have same : π (0,(k*l-t*j) • b) = π (0,a) := by
    rw [show ((0:ℤ),(k*l-t*j) • b) = (k*l-t*j) • ((0:ℤ),b) by simp,
      map_zsmul,eval,← mul_smul,← id,hit]
  exact congrArg Prod.snd (ax.window_unique (L := 0) le_rfl (by simpa using pos)
    le_rfl (by simpa using pos) same)

theorem many_negative [Fintype H] (data : Data f (step H) A B p r P)
    (cap : Cap H d) (count : (d:ℤ)*p ≤ (C:ℤ)+1)
    (pos : 0 < g.1) (up : g.1 ≤ p) (many : C ≤ rowCount A f g)
    (tb : T ⊆ B) (large : ∀ i ∈ T, (C:ℤ)*p ≤ -(f i).1)
    (top : (T.card:ℤ) = p*Fintype.card H) (two : 2 ≤ T.card) :
    B = T ∧ g.1 = p ∧ (∀ i ∈ A, f i = g) ∧ Generated H ∧
      ∃ q, (∀ i ∈ B, project g (f i) = q) ∧ ∀ y, ∃ j : ℤ, j • q = y := by
  have le := data.prior (cardinal_cap H)
  rw [mul_comm] at le
  have eq : T = B := eq_of_subset_of_card_le tb (by omega)
  subst T
  have bal : Balance f A B (step H) :=
    ⟨data.dis,data.neg_live,fun i hi => (data.pos i hi).1,fun i hi => (data.neg i hi).2,data.atom.zero⟩
  have ok : Regular f A p := fun i hi => ⟨(data.pos i hi).1.le,(data.pos i hi).2⟩
  have full := ok.full data.hp.le cap pos (by omega)
  have ax := line pos
  obtain ⟨inst,size⟩ := ax.size (surject g)
  have qle := mul_le_mul_of_nonneg_right up (by omega : 0 ≤ (Fintype.card H:ℤ))
  have bound := mul_le_mul_of_nonneg_right up (by omega : 0 ≤ (d:ℤ))
  have num : ((g.1.toNat*d:ℕ):ℤ) = g.1*d := by rw [Nat.cast_mul,Int.toNat_of_nonneg pos.le]
  have h := mul_le_mul_of_nonneg_right
    (by rw [mul_comm] at count; omega : ((g.1.toNat*d:ℕ):ℤ)-1 ≤ C) data.hp.le
  obtain ⟨len,zero⟩ := maximum (d := g.1.toNat*d) bal data.atom full (linear cap g pos)
    data.hp.le ok (Subset.rfl : B ⊆ B) (fun i hi => h.trans (large i hi)) (by omega)
  have hh : 0 < (Fintype.card H:ℤ) := by exact_mod_cast Fintype.card_pos (α := H)
  have peak : g.1 = p := mul_right_cancel₀ hh.ne' (by omega)
  have same (i : ι) (hi : i ∈ A) : f i = g :=
    ax.only (p := p) (by rw [first]; omega) (data.pos i hi).1 (data.pos i hi).2 (zero i hi)
  have neg := inverse data.atom ax (Span.uniform same) bal.dis bal.live bal.neg
  obtain ⟨q,proj,gen⟩ := top_same neg len two
  exact ⟨rfl,peak,same,label_generator ax (surject g) ⟨q,gen⟩,q,proj,gen⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

section Index

variable {α : Type} {h : ι → α} {m : Multiset α} {t : Finset ι}

def entries (h : ι → α) (A : Finset ι) := A.val.map h

theorem entries_size (h : ι → α) (A : Finset ι) : (entries h A).card = A.card :=
  Multiset.card_map ..

theorem entries_zero : entries h A = 0 ↔ A = ∅ :=
  Multiset.map_eq_zero.trans val_eq_zero

theorem entries_mem {x : α} : x ∈ entries h A ↔ ∃ i ∈ A, h i = x :=
  Multiset.mem_map

theorem entries_count (h : ι → α) (A : Finset ι) (x : α) :
    (entries h A).count x = rowCount A h x := by
  unfold entries rowCount
  rw [Multiset.count_map,← filter_val]
  exact congrArg Finset.card (filter_congr fun _ _ => eq_comm)

theorem entries_insert {i : ι} (out : i ∉ A) (h : ι → α) :
    entries h (insert i A) = h i ::ₘ entries h A := by
  rw [entries,insert_val,Multiset.ndinsert_of_notMem out,Multiset.map_cons]
  rfl

theorem entries_mono (sub : t ⊆ A) (h : ι → α) : entries h t ≤ entries h A :=
  Multiset.map_le_map (val_le_iff.mpr sub)

theorem entries_part (le : m ≤ entries h A) : ∃ t ⊆ A, entries h t = m := by
  induction m using Multiset.induction_on generalizing A with
  | empty => exact ⟨∅,empty_subset _,entries_zero.mpr rfl⟩
  | @cons z m ih =>
    obtain ⟨i,hi,rfl⟩ := entries_mem.mp (Multiset.mem_of_le le (Multiset.mem_cons_self ..))
    have e := entries_insert (notMem_erase i A) h
    rw [insert_erase hi] at e
    rw [e,Multiset.cons_le_cons_iff] at le
    obtain ⟨t,sub,eq⟩ := ih le
    have out : i ∉ t := fun hit => notMem_erase _ _ (sub hit)
    exact ⟨insert i t,insert_subset hi (sub.trans (erase_subset ..)),by rw [entries_insert out,eq]⟩

theorem entries_of (m : Multiset α) : ∃ A : Finset (α × ℕ), entries Prod.fst A = m := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨∅,entries_zero.mpr rfl⟩
  | @cons z m ih =>
    obtain ⟨A,eq⟩ := ih
    have out : (z,A.sup Prod.snd+1) ∉ A := by
      intro hit
      have le : A.sup Prod.snd + 1 ≤ A.sup Prod.snd := le_sup (f := Prod.snd) hit
      omega
    exact ⟨_,by rw [entries_insert out,eq]⟩

end Index

theorem entries_sum (f : ι → G) (A : Finset ι) : (entries f A).sum = ∑ i ∈ A, f i := rfl

def Reach (a : Multiset G) (y : G) := ∃ u ≤ a, u.sum = y

theorem reach_entries {y : G} : Reach (entries f A) y ↔ Hit f A y := by
  constructor
  · rintro ⟨u,sub,eq⟩
    obtain ⟨t,ta,rfl⟩ := entries_part sub
    exact ⟨t,ta,eq⟩
  rintro ⟨t,ta,eq⟩
  exact ⟨_,entries_mono ta f,eq⟩

theorem entries_neg (f : ι → G) (A : Finset ι) :
    (entries (fun i => -f i) A).sum = need f A := Multiset.sum_map_neg

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

namespace IndexEquality

scoped instance (priority := high) indexProdEq {α β : Type} :
    DecidableEq (α × β) := fun _ _ => Classical.propDecidable _

end IndexEquality

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

def Minimal (a b : Multiset G) : Prop :=
  ∀ u ≤ b, Reach a u.sum → u = 0 ∨ u = b

structure Pair (w : G →+ ℤ) (p r : ℤ) (a b : Multiset G) : Prop where
  left : Inside w 1 p a
  right : Inside w 1 r b
  live : b ≠ 0
  eq : a.sum = b.sum
  least : Minimal a b

theorem Pair.index (h : Pair w p r a b) :
    ∃ A B : Finset (G × ℕ), entries Prod.fst A = a ∧
      entries (fun i => -i.1) B = b ∧ Balance Prod.fst A B w ∧ Atom Prod.fst (A ∪ B) := by
  obtain ⟨A,ea⟩ := entries_of a
  obtain ⟨B,eb⟩ := entries_of (b.map (fun t => -t))
  have eb' : entries (fun i => -i.1) B = b := by
    rw [show entries (fun i => -i.1) B = (entries Prod.fst B).map (fun t => -t) by
      unfold entries; rw [Multiset.map_map]; rfl]
    rw [eb,Multiset.map_map,show (fun t : G => -t) ∘ (fun t => -t) = id from
      funext fun t => neg_neg t,Multiset.map_id]
  have pos (i) (hi : i ∈ A) : 0 < w i.1 :=
    (h.left i.1 (by rw [← ea]; exact entries_mem.mpr ⟨_,hi,rfl⟩)).1
  have neg (i) (hi : i ∈ B) : w i.1 < 0 := by
    have := (h.right (-i.1) (by rw [← eb']; exact entries_mem.mpr ⟨_,hi,rfl⟩)).1
    rw [map_neg] at this
    omega
  have dis : Disjoint A B := disjoint_left.mpr fun i ha hb => (pos i ha).not_gt (neg i hb)
  have bal : Balance Prod.fst A B w := by
    refine ⟨dis,nonempty_iff_ne_empty.mpr (fun e => h.live (eb'.symm.trans (entries_zero.mpr e))),
      pos,neg,?_⟩
    rw [sum_union dis,← entries_sum,ea,h.eq,← eb',entries_neg,need,neg_add_cancel]
  refine ⟨A,B,ea,eb',bal,bal.atom.mpr ?_⟩
  intro u ub hit
  have sub := entries_mono ub (fun i => -i.1)
  rw [eb'] at sub
  have found : Reach a (entries (fun i => -i.1) u).sum := by
    rw [← ea,reach_entries,entries_neg]
    exact hit
  rcases h.least _ sub found with null|all'
  · exact Or.inl (entries_zero.mp null)
  right
  apply eq_of_subset_of_card_le ub
  rw [← entries_size (fun i => -i.1) B,← entries_size (fun i => -i.1) u,all',eb']

variable {l m : Multiset (ℤ × H)}

theorem Pair.prior (h : Pair (step H) p r l m) (hp : 0 < p) (cap : Cap H d) :
    (m.card:ℤ) ≤ d*p := by
  obtain ⟨A,B,ea,eb,bal,atom⟩ := h.index
  have good (i) (hi : i ∈ B) : -(r) ≤ step H i.1 ∧ step H i.1 < 0 := by
    have := h.right (-i.1) (by rw [← eb]; exact entries_mem.mpr ⟨_,hi,rfl⟩)
    rw [map_neg] at this
    omega
  have hr : 0 < r := by
    obtain ⟨i,hi⟩ := bal.live
    have := good i hi
    omega
  have data : Data Prod.fst (step H) A B p r (-(∑ i ∈ B, step H i.1)) :=
    ⟨atom,bal.dis,bal.live,hp,hr,fun i hi => h.left i.1 (by
      rw [← ea]; exact entries_mem.mpr ⟨_,hi,rfl⟩),good,rfl⟩
  rw [← eb,entries_size]
  exact data.prior cap

theorem Pair.area [Fintype H] (h : Pair (step H) p r l m) (hp : 0 ≤ p) (cap : Cap H d)
    (hc : 0 < C) (count : (d:ℤ)*p ≤ (C:ℤ)+1) {U : Finset (ℤ × H)}
    (many : ∀ u ∈ U, C ≤ l.count u)
    {y : Multiset (ℤ × H)} (sub : y ≤ m) (large : Above (step H) ((C:ℤ)*p) y) :
    (U.card:ℤ)*y.card ≤ p*Fintype.card H := by
  obtain ⟨A,B,ea,eb,bal,atom⟩ := h.index
  rw [← eb] at sub
  obtain ⟨T,tb,eq⟩ := entries_part sub
  rw [← eq,entries_size]
  refine Census.area bal atom hp ?_ cap hc count tb ?_ ?_
  · intro i hi
    have val := h.left i.1 (by rw [← ea]; exact entries_mem.mpr ⟨_,hi,rfl⟩)
    exact ⟨le_trans (by decide : (0:ℤ) ≤ 1) val.1,val.2⟩
  · intro i hi
    have val := large (-i.1) (by rw [← eq]; exact entries_mem.mpr ⟨_,hi,rfl⟩)
    rw [map_neg] at val
    exact val
  intro u hu
  rw [← entries_count,ea]
  exact many u hu

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

def Supported (S : Finset G) (a : Multiset G) := ∀ z ∈ a, z ∈ S

def Extend (S : Finset G) (a : Multiset G) (y : G) :=
  ∃ b, Supported S b ∧ Reach (a+b) y

theorem Supported.inside (sub : Supported S b)
    (ok : ∀ z ∈ S, 1 ≤ w z ∧ w z ≤ p) : Inside w 1 p b :=
  fun z hz => ok z (sub z hz)

theorem Inside.regular {h : ι → ℤ × H} (ok : Inside (step H) 1 p (entries h A)) :
    Regular h A p := by
  intro i hi
  have val := ok _ (entries_mem.mpr ⟨_,hi,rfl⟩)
  exact ⟨(by decide : (0:ℤ) ≤ 1).trans val.1,val.2⟩

omit [AddCommGroup G] in
theorem trim_more {κ : Type} {h : κ → G} {E : Finset κ} (ea : entries f A = a)
    (eb : entries h E = a+b) (high : ∀ z ∈ S, C ≤ a.count z) (sub : Supported S b) :
    Trim h E f A C := by
  intro z
  rw [← entries_count,← entries_count,ea,eb,Multiset.count_add]
  by_cases hit : z ∈ b
  · have := high z (sub z hit)
    omega
  rw [Multiset.count_eq_zero.mpr hit,add_zero]

theorem from_lower {g y : G} (axis : Axis w g π) (hg : g ∈ S)
    (ea : entries f A = a) (low : Below f A w π y) : Extend S a y := by
  obtain ⟨t,ta,proj,le⟩ := low
  obtain ⟨j,eq⟩ := (axis.kernel (y-∑ i ∈ t, f i)).mp (by rw [map_sub,proj,sub_self])
  have non : 0 ≤ j := by
    have e := congrArg w eq
    rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id] at e
    by_contra! lt
    have := mul_neg_of_neg_of_pos lt axis.pos
    omega
  refine ⟨Multiset.replicate j.toNat g,fun z hz => (Multiset.mem_replicate.mp hz).2.symm ▸ hg,
    entries f t + Multiset.replicate j.toNat g,?_,?_⟩
  · rw [← ea]
    exact add_le_add_left (entries_mono ta f) _
  rw [Multiset.sum_add,entries_sum,Multiset.sum_replicate,← natCast_zsmul,
    Int.toNat_of_nonneg non,← eq,add_sub_cancel]

theorem extend_lower {y : G} (direction : ∃ g ∈ S, Axis w g π)
    (cap : Cap Q d) (hp : 0 ≤ p) (enough : d ≤ C+1)
    (ea : entries f A = a) (high : ∀ z ∈ S, C ≤ a.count z)
    (ok : ∀ z ∈ S, 1 ≤ w z ∧ w z ≤ p) (base : Inside w 1 p a)
    {κ : Type} {h : κ → G} {E : Finset κ} (eb : entries h E = a+b) (sub : Supported S b) :
    Extend S a y ↔ Below h E w π y := by
  constructor
  · rintro ⟨c,supp,reach⟩
    obtain ⟨T,et⟩ := entries_of (a+c)
    rw [← et,reach_entries] at reach
    obtain ⟨u,ut,eq⟩ := reach
    have match' : Trim Prod.fst T h E C :=
      fun z => (trim_more ea et high supp z).trans (trim_more ea eb high sub z).symm
    have good : Inside w 1 p (entries Prod.fst T) := by rw [et]; exact base.add (supp.inside ok)
    apply match'.below (w := w) (π := π) cap hp _ enough le_rfl
      (show Agree w π (((d:ℤ)-1)*p) y y from ⟨rfl,rfl⟩)
    · exact ⟨u,ut,by rw [eq],by rw [eq]⟩
    intro i hi
    have val := good _ (entries_mem.mpr ⟨_,hi,rfl⟩)
    exact ⟨(by decide : (0:ℤ) ≤ 1).trans val.1,val.2⟩
  intro lower
  obtain ⟨g,hg,axis⟩ := direction
  have good : Inside w 1 p (entries h E) := by rw [eb]; exact base.add (sub.inside ok)
  apply from_lower axis hg ea
  refine (trim_more ea eb high sub).below (w := w) (π := π) cap hp ?_ enough le_rfl
    (show Agree w π (((d:ℤ)-1)*p) y y from ⟨rfl,rfl⟩) lower
  intro i hi
  have val := good _ (entries_mem.mpr ⟨_,hi,rfl⟩)
  exact ⟨(by decide : (0:ℤ) ≤ 1).trans val.1,val.2⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

structure Level (H : Type) [AddCommGroup H] (d : ℕ) (p : ℤ) (C : ℕ) : Prop where
  cap : Cap H d
  hp : 0 < p
  hc : 0 < C
  enough : (d:ℤ)*p ≤ (C:ℤ)+1

structure Seed (w : G →+ ℤ) (p : ℤ) (C : ℕ) (S : Finset G) (a : Multiset G) : Prop where
  base : Inside w 1 p a
  ok : ∀ z ∈ S, 1 ≤ w z ∧ w z ≤ p
  high : ∀ z ∈ S, C ≤ a.count z

variable {m x y : Multiset (ℤ × H)} {U : Finset (ℤ × H)} {g : ℤ × H}

theorem Level.size (lev : Level H d p C) (seed : Seed (step H) p C U m) (hg : g ∈ U) :
    g.1.toNat*d ≤ C+1 ∧ ((↑(g.1.toNat*d):ℤ)-1)*p ≤ (C:ℤ)*p := by
  have bounds : 1 ≤ g.1 ∧ g.1 ≤ p := seed.ok g hg
  have hi := mul_le_mul_of_nonneg_left bounds.2 (show 0 ≤ (d:ℤ) by omega)
  rw [mul_comm] at hi
  have val : ((g.1.toNat*d:ℕ):ℤ) = g.1*d := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
  have := lev.enough
  exact ⟨by omega,mul_le_mul_of_nonneg_right (by omega) lev.hp.le⟩

theorem Level.lower (lev : Level H d p C) (seed : Seed (step H) p C U m)
    (hg : g ∈ U) {f : ι → ℤ × H} (ea : entries f A = m+x) (sub : Supported U x)
    (z : ℤ × H) : Extend U m z ↔ Below f A (step H) (project g) z := by
  obtain ⟨E,ee⟩ := entries_of m
  have pos : 0 < g.1 := (seed.ok g hg).1
  exact extend_lower ⟨g,hg,line pos⟩ (linear lev.cap g pos) lev.hp.le (lev.size seed hg).1
    ee seed.high seed.ok seed.base ea sub

theorem Level.hit (lev : Level H d p C) (seed : Seed (step H) p C U m) (live : U.Nonempty)
    (sub : Supported U x) (z : ℤ × H) :
    Reach (m+x) z ↔ Extend U m z ∧ Extend U m ((m+x).sum-z) := by
  obtain ⟨g,hg⟩ := live
  obtain ⟨A,ea⟩ := entries_of (m+x)
  have pos : 0 < g.1 := (seed.ok g hg).1
  have inside : Inside (step H) 1 p (entries Prod.fst A) := by
    rw [ea]; exact seed.base.add (sub.inside seed.ok)
  have full : Full Prod.fst A (step H) (project g) := by
    apply inside.regular.full lev.hp.le lev.cap pos
    rw [← entries_count,ea,Multiset.count_add]
    have := seed.high g hg
    have := lev.enough
    omega
  rw [lev.lower seed hg ea sub,lev.lower seed hg ea sub,← ea,reach_entries,full.iff,entries_sum]

theorem Level.stable (lev : Level H d p C) (seed : Seed (step H) p C U m)
    (hg : g ∈ U) {z t : ℤ × H}
    (agree : Agree (step H) (project g) ((C:ℤ)*p) z t) :
    Extend U m z ↔ Extend U m t := by
  obtain ⟨A,ea⟩ := entries_of (m+0)
  have no : Supported U 0 := fun _ h => (Multiset.notMem_zero _ h).elim
  rw [lev.lower seed hg ea no,lev.lower seed hg ea no]
  have pos : 0 < g.1 := (seed.ok g hg).1
  have inside : Inside (step H) 1 p (entries Prod.fst A) := by
    rw [ea,add_zero]; exact seed.base
  have eq : Trim Prod.fst A Prod.fst A C := fun _ => rfl
  obtain ⟨few,cost⟩ := lev.size seed hg
  exact ⟨eq.below (linear lev.cap g pos) lev.hp.le inside.regular few cost agree,
    eq.below (linear lev.cap g pos) lev.hp.le inside.regular few cost ⟨agree.1.symm,agree.2.symm⟩⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

def Guard (P : G → Prop) (b : Multiset G) : Prop :=
  ∀ u v, b = u+v → P u.sum → P v.sum → u = 0 ∨ v = 0

theorem guard_cons {P : G → Prop} {z : G} :
    Guard P (z ::ₘ b) ↔
      ∀ u v, b = u+v → P (z+u.sum) → P v.sum → v = 0 := by
  constructor
  · intro h u v eq one two
    exact (h (z ::ₘ u) v (by rw [Multiset.cons_add,eq])
      (by rw [Multiset.sum_cons]; exact one) two).resolve_left Multiset.cons_ne_zero
  intro h u v eq one two
  have mem : z ∈ u+v := eq ▸ Multiset.mem_cons_self ..
  rcases Multiset.mem_add.mp mem with left|right
  · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem left
    rw [Multiset.cons_add,← Multiset.singleton_add,← Multiset.singleton_add] at eq
    rw [Multiset.sum_cons] at one
    exact Or.inr (h _ _ (add_left_cancel eq) one two)
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem right
  rw [add_comm,Multiset.cons_add,← Multiset.singleton_add,← Multiset.singleton_add] at eq
  rw [Multiset.sum_cons] at two
  exact Or.inl (h _ _ (add_left_cancel eq) two one)

theorem Above.append (one : Above w L a) (two : Above w L b) : Above w L (a+b) :=
  fun z hz => (Multiset.mem_add.mp hz).elim (one z) (two z)

theorem Above.nonneg (one : Above w 1 a) : 0 ≤ w a.sum :=
  (Int.natCast_nonneg _).trans (bag_positive w a one)

theorem Above.weaken (one : Above w L a) (hl : 1 ≤ L) : Above w 1 a :=
  fun z hz => hl.trans (one z hz)

theorem Above.moved (one : Above w L a) {δ : G} (step : 0 ≤ w δ) :
    Above w L (move δ a) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
  rw [map_add]
  have := one x hx
  omega

theorem guard_change {z t : G} {P : G → Prop} (rest : Above w 1 b)
    (eq : ∀ y, 0 ≤ w y → (P (z+y) ↔ P (t+y))) :
    Guard P (z ::ₘ b) ↔ Guard P (t ::ₘ b) := by
  rw [guard_cons,guard_cons]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  apply forall_congr'
  intro same
  have ok : Above w 1 u :=
    fun x hx => rest x (by rw [same]; exact Multiset.mem_add.mpr (Or.inl hx))
  rw [eq u.sum ok.nonneg]

theorem guard_move {P : G → Prop} {δ : G} (step : 0 ≤ w δ) (hl : 1 ≤ L)
    (base : Above w 1 c) (eq : ∀ z, L ≤ w z → (P (z+δ) ↔ P z)) :
    Moves w L (fun b => Guard P (c+b)) δ := by
  intro a b ha hb
  induction b using Multiset.induction_on generalizing a with
  | empty => simp [move]
  | @cons z b ih =>
    have top := hb z (Multiset.mem_cons_self ..)
    have tail : Above w L b := fun x hx => hb x (Multiset.mem_cons_of_mem hx)
    have next : Above w L (z ::ₘ a) := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl|mem
      · exact top
      exact ha x mem
    have e := ih _ next tail
    simp only [Multiset.cons_add,Multiset.add_cons] at e
    dsimp only
    rw [show move δ (z ::ₘ b) = (z+δ) ::ₘ move δ b from Multiset.map_cons ..,
      Multiset.add_cons,Multiset.add_cons,Multiset.add_cons,Multiset.add_cons,← e]
    apply guard_change (base.append ((ha.append (tail.moved step)).weaken hl))
    intro y hy
    rw [add_right_comm z δ y]
    exact eq _ (by rw [map_add]; omega)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

def Common (p D : ℤ) := ∀ z : ℤ, 1 ≤ z → z ≤ p → ∃ q : ℕ, (q:ℤ)*z = D

variable {m x y : Multiset (ℤ × H)} {U : Finset (ℤ × H)} {g : ℤ × H}

theorem Level.positive (lev : Level H d p C) : 1 ≤ (C:ℤ)*p := by
  have := lev.hc
  exact Int.mul_pos (by omega) lev.hp

theorem Level.periodic (lev : Level H d p C) (seed : Seed (step H) p C U m)
    (small : Above (step H) 1 y) (common : Common p D) (pos : 0 ≤ D) :
    Periodic (step H) U ((C:ℤ)*p) D (fun b => Guard (Extend U m) (y+b)) := by
  intro g hg
  have bounds : 1 ≤ g.1 ∧ g.1 ≤ p := seed.ok g hg
  obtain ⟨q,val⟩ := common g.1 bounds.1 bounds.2
  have weight : step H (q • g) = D := by rw [map_nsmul,nsmul_eq_mul]; exact val
  refine ⟨q,weight,guard_move (by rwa [weight]) lev.positive small ?_⟩
  intro z hz
  apply lev.stable seed hg
  constructor
  · rw [map_add,map_nsmul,(line (g := g) bounds.1).vanish,smul_zero,add_zero]
  rw [map_add,weight]
  omega

theorem Level.test (lev : Level H d p C) (seed : Seed (step H) p C U m) (live : U.Nonempty)
    (sub : Supported U x) (bal : (m+x).sum = y.sum) :
    Minimal (m+x) y ↔ Guard (Extend U m) y := by
  constructor
  · intro least u v eq good other
    have le : u ≤ y := by rw [eq]; exact Multiset.le_add_right ..
    have rest : (m+x).sum-u.sum = v.sum := by rw [bal,eq,Multiset.sum_add,add_sub_cancel_left]
    have reach := (lev.hit seed live sub u.sum).mpr ⟨good,rest.symm ▸ other⟩
    rcases least _ le reach with null|all'
    · exact Or.inl null
    right
    rw [all'] at eq
    exact add_left_cancel (show y+v = y+0 by rw [← eq,add_zero])
  intro guard u le reach
  obtain ⟨v,eq⟩ := Multiset.le_iff_exists_add.mp le
  obtain ⟨good,other⟩ := (lev.hit seed live sub u.sum).mp reach
  rw [bal,eq,Multiset.sum_add,add_sub_cancel_left] at other
  rcases guard u v eq good other with null|end'
  · exact Or.inl null
  rw [end',add_zero] at eq
  exact Or.inr eq.symm

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

section Clip

variable {α : Type} {U : Finset α} {m x t : Multiset α}

def clip (U : Finset α) (C : ℕ) (t : Multiset α) := t ∩ (C • U.val)

def active (U : Finset α) (C : ℕ) (m : Multiset α) := U.filter fun z => C ≤ m.count z

theorem active_mem {z : α} : z ∈ active U C m ↔ z ∈ U ∧ C ≤ m.count z := mem_filter

theorem clip_left (U : Finset α) (C : ℕ) (t : Multiset α) : clip U C t ≤ t := by
  rw [clip,← Multiset.inf_eq_inter]; exact inf_le_left

theorem clip_right (U : Finset α) (C : ℕ) (t : Multiset α) : clip U C t ≤ C • U.val := by
  rw [clip,← Multiset.inf_eq_inter]; exact inf_le_right

theorem clip_value (C : ℕ) (t : Multiset α) {z : α} (hz : z ∈ U) :
    (clip U C t).count z = min (t.count z) C := by
  rw [clip,Multiset.count_inter,Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem U.nodup hz,mul_one]

theorem clip_split (eq : clip U C t = m) (sub : Supported U t) :
    ∃ x, Supported (active U C m) x ∧ t = m+x := by
  have le := clip_left U C t
  rw [eq] at le
  obtain ⟨x,hx⟩ := Multiset.le_iff_exists_add.mp le
  refine ⟨x,?_,hx⟩
  intro z hz
  have hu := sub z (by rw [hx]; exact Multiset.mem_add.mpr (Or.inr hz))
  refine active_mem.mpr ⟨hu,?_⟩
  have cnt := clip_value C t hu
  rw [eq,hx,Multiset.count_add] at cnt
  have := Multiset.count_pos.mpr hz
  omega

theorem clip_add (le : m ≤ C • U.val) (sub : Supported (active U C m) x) :
    clip U C (m+x) = m := by
  apply Multiset.ext.mpr
  intro z
  by_cases mem : z ∈ x
  · obtain ⟨hu,hi⟩ := active_mem.mp (sub z mem)
    have lo := Multiset.count_le_of_le z le
    rw [Multiset.count_nsmul,Multiset.count_eq_one_of_mem U.nodup hu,mul_one] at lo
    rw [clip_value C _ hu,Multiset.count_add]
    omega
  rw [clip,Multiset.count_inter,Multiset.count_add,Multiset.count_eq_zero_of_notMem mem,add_zero,min_eq_left (Multiset.count_le_of_le z le)]

end Clip

theorem Inside.restrict (ok : Inside w L r b) (sub : a ≤ b) : Inside w L r a :=
  fun z hz => ok z (Multiset.mem_of_le sub hz)

def upper (w : G →+ ℤ) (L : ℤ) (b : Multiset G) := b.filter (fun z => ¬ w z < L)

theorem split_upper (w : G →+ ℤ) (L : ℤ) (b : Multiset G) :
    slice w L b + upper w L b = b := Multiset.filter_add_not _ _

theorem Inside.upper (ok : Inside w 1 r b) (L : ℤ) :
    Inside w L r (Census.upper w L b) := by
  intro z hz
  obtain ⟨mem,hi⟩ := Multiset.mem_filter.mp hz
  exact ⟨not_lt.mp hi,(ok z mem).2⟩

theorem restore (low : Inside w 1 (L-1) a) (high : Inside w L r b) :
    slice w L (a+b) = a ∧ upper w L (a+b) = b := by
  have split : slice w L (a+b) = a := by
    unfold slice
    rw [Multiset.filter_add,Multiset.filter_eq_self.mpr
      (fun z hz => show w z < L by have := low z hz; omega),
      Multiset.filter_eq_nil.mpr (fun z hz => (high z hz).1.not_gt),add_zero]
  have back := split_upper w L (a+b)
  rw [split] at back
  exact ⟨split,add_left_cancel back⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

abbrev Frame (G : Type) := Multiset G × Multiset G × ℕ

def tag (w : G →+ ℤ) (U : Finset G) (C : ℕ) (L : ℤ) (t : Multiset G × Multiset G) :
    Frame G := (clip U C t.1,slice w L t.2,(upper w L t.2).card)

def family (w : G →+ ℤ) (U : Finset G) (p r : ℤ) :=
  {t : Multiset G × Multiset G | Supported U t.1 ∧ Pair w p r t.1 t.2}

def piece (w : G →+ ℤ) (U : Finset G) (C : ℕ) (p L : ℤ) (j : Frame G) (r : ℤ) :=
  {t ∈ family w U p r | tag w U C L t = j}

def volume (w : G →+ ℤ) (U : Finset G) (C : ℕ) (p L : ℤ) (j : Frame G) (r : ℤ) : ℤ :=
  (piece w U C p L j r).ncard

def frames (w : G →+ ℤ) (U : Finset G) (C : ℕ) (p L : ℤ) :=
  {j : Frame G | ∃ r, (piece w U C p L j r).Nonempty}

def total (w : G →+ ℤ) (U : Finset G) (p r : ℤ) : ℤ := (family w U p r).ncard

variable {U : Finset G} {j : Frame G} {t : Multiset G × Multiset G}

structure Valid (w : G →+ ℤ) (U : Finset G) (C : ℕ) (p L : ℤ) (j : Frame G) : Prop where
  seed : Seed w p C (active U C j.1) j.1
  sub : Supported U j.1
  le : j.1 ≤ C • U.val
  low : Inside w 1 (L-1) j.2.1
  live : 0 < j.2.1.card+j.2.2

theorem tag_eq :
    tag w U C L t = j ↔ clip U C t.1 = j.1 ∧ slice w L t.2 = j.2.1 ∧
      (upper w L t.2).card = j.2.2 := by
  rcases j with ⟨m,c,k⟩
  simp only [tag,Prod.mk.injEq]

theorem tag_size (eq : tag w U C L t = j) : t.2.card = j.2.1.card+j.2.2 := by
  obtain ⟨_,low,hi⟩ := tag_eq.mp eq
  have val := congrArg Multiset.card (split_upper w L t.2)
  rw [Multiset.card_add,low,hi] at val
  exact val.symm

theorem valid (ok : ∀ z ∈ U, 1 ≤ w z ∧ w z ≤ p) (hit : j ∈ frames w U C p L) :
    Valid w U C p L j := by
  obtain ⟨r,t,⟨sub,h⟩,eq⟩ := hit
  have size := tag_size eq
  obtain ⟨left,low,_⟩ := tag_eq.mp eq
  have le := clip_left U C t.1
  rw [left] at le
  have many := Multiset.card_pos.mpr h.live
  refine ⟨⟨h.left.restrict le,fun z hz => ok z (active_mem.mp hz).1,
    fun z hz => (active_mem.mp hz).2⟩,fun z hz => sub z (Multiset.mem_of_le le hz),
    ?_,?_,by omega⟩
  · rw [← left]
    exact clip_right ..
  rw [← low]
  exact h.right.slice _

theorem decompose (mem : t ∈ piece w U C p L j r) :
    ∃ a b, Supported (active U C j.1) a ∧ Inside w L r b ∧ b.card = j.2.2 ∧
      t = (j.1+a,j.2.1+b) := by
  obtain ⟨⟨sub,h⟩,eq⟩ := mem
  obtain ⟨left,low,num⟩ := tag_eq.mp eq
  obtain ⟨a,sa,ea⟩ := clip_split left sub
  refine ⟨a,_,sa,h.right.upper L,num,Prod.ext ea ?_⟩
  rw [← low]
  exact (split_upper w L t.2).symm

theorem Level.area [Fintype H] (lev : Level H d p C) {U : Finset (ℤ × H)} {j : Frame (ℤ × H)}
    (hit : j ∈ frames (step H) U C p ((C:ℤ)*p)) :
    ((active U C j.1).card:ℤ)*j.2.2 ≤ p*Fintype.card H := by
  obtain ⟨r,t,⟨_,h⟩,eq⟩ := hit
  obtain ⟨left,_,num⟩ := tag_eq.mp eq
  rw [← num]
  apply h.area lev.hp.le lev.cap lev.hc lev.enough _ (Multiset.filter_le _ _)
    (h.right.upper _).above
  intro z hz
  have high := (active_mem.mp hz).2
  rw [← left] at high
  exact high.trans (Multiset.count_le_of_le z (clip_left ..))

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

theorem Level.finite [Fintype H] (lev : Level H d p C) (U : Finset (ℤ × H)) (r : ℤ) :
    (family (step H) U p r).Finite := by
  let M := ((d:ℤ)*p).toNat
  let V := (step_windows (H := H) r).toFinset
  apply ((bags U ((M:ℤ)*r).toNat ×ˢ bags V M).finite_toSet).subset
  rintro t ⟨sub,h⟩
  have len := h.prior lev.hp lev.cap
  have le : t.2.card ≤ M := by unfold M; omega
  have pos : 0 ≤ r := by
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h.live
    have := h.right z hz
    omega
  have weight := (bag_weight (step H) _ h.right).2
  have bound := bag_positive (step H) _ h.left.above
  rw [h.eq] at bound
  have lo := mul_le_mul_of_nonneg_right (show (t.2.card:ℤ) ≤ M by omega) pos
  refine mem_product.mpr ⟨mem_bags sub (by omega),mem_bags ?_ le⟩
  intro z hz
  exact (Set.Finite.mem_toFinset _).mpr (h.right z hz)

theorem Level.frames [Fintype H] (lev : Level H d p C) (U : Finset (ℤ × H)) (L : ℤ) :
    (Census.frames (step H) U C p L).Finite := by
  let M := ((d:ℤ)*p).toNat
  let V := (step_windows (H := H) (L-1)).toFinset
  apply (((C • U.val).powerset.toFinset ×ˢ bags V M ×ˢ range (M+1)).finite_toSet).subset
  rintro j ⟨r,t,⟨_,h⟩,eq⟩
  have cnt := tag_size eq
  have len := h.prior lev.hp lev.cap
  have le : j.2.1.card+j.2.2 ≤ M := by unfold M; omega
  obtain ⟨left,low,_⟩ := tag_eq.mp eq
  refine mem_product.mpr ⟨?_,mem_product.mpr
    ⟨mem_bags ?_ (by omega),mem_range.mpr (by omega)⟩⟩
  · rw [← left,Multiset.mem_toFinset,Multiset.mem_powerset]
    exact clip_right ..
  intro z hz
  rw [← low] at hz
  exact (Set.Finite.mem_toFinset _).mpr (h.right.slice L z hz)

theorem Level.sum [Fintype H] (lev : Level H d p C) (U : Finset (ℤ × H)) (L r : ℤ) :
    total (step H) U p r =
      ∑ j ∈ (lev.frames U L).toFinset, volume (step H) U C p L j r := by
  apply partition (lev.finite U r) (tag (step H) U C L)
  intro t mem
  exact (Set.Finite.mem_toFinset _).mpr ⟨r,t,mem,rfl⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

def offset (j : Frame G) := j.1.sum-j.2.1.sum

theorem balanced {j : Frame G} :
    offset j + a.sum = b.sum ↔ (j.1+a).sum = (j.2.1+b).sum := by
  rw [offset,Multiset.sum_add,Multiset.sum_add]
  constructor
  · intro e
    rw [← e]
    abel
  intro e
  rw [show j.1.sum = j.2.1.sum+b.sum-a.sum from eq_sub_of_add_eq e]
  abel

theorem Inside.pack (lo : Inside w 1 (L-1) a) (hi : Inside w L r b) (hl : 1 ≤ L)
    (top : L-1 ≤ r) : Inside w 1 r (a+b) := by
  intro z hz
  rcases Multiset.mem_add.mp hz with left|right
  · have := lo z left; omega
  have := hi z right; omega

theorem Level.bijection (lev : Level H d p C) (v : Valid (step H) U C p ((C:ℤ)*p) j)
    (live : (active U C j.1).Nonempty) (top : (C:ℤ)*p-1 ≤ r) :
    volume (step H) U C p ((C:ℤ)*p) j r =
      count (step H) (active U C j.1) ((C:ℤ)*p) j.2.2 (offset j)
        (fun b => Guard (Extend (active U C j.1) j.1) (j.2.1+b)) r := by
  unfold volume count
  symm
  apply congrArg (Nat.cast : ℕ → ℤ)
  apply Set.ncard_congr (fun t _ => (j.1+t.1,j.2.1+t.2))
  · rintro ⟨x,y⟩ ⟨supp,inside,num,guard,bal⟩
    change Supported (active U C j.1) x at supp
    change Inside (step H) ((C:ℤ)*p) r y at inside
    change y.card = j.2.2 at num
    have eq := (balanced (a := x) (b := y) (j := j)).mp bal
    obtain ⟨low,hi⟩ := restore v.low inside
    refine ⟨⟨?_,v.seed.base.add (supp.inside v.seed.ok),v.low.pack inside lev.positive top,
      ?_,eq,(lev.test v.seed live supp eq).mpr guard⟩,tag_eq.mpr
      ⟨clip_add v.le supp,low,by change (upper (step H) _ (j.2.1+y)).card = _; rwa [hi]⟩⟩
    · intro z hz
      exact (Multiset.mem_add.mp hz).elim (v.sub z) (fun h => (active_mem.mp (supp z h)).1)
    apply Multiset.card_pos.mp
    rw [Multiset.card_add,num]
    exact v.live
  · rintro ⟨x,y⟩ ⟨a,b⟩ _ _ eq
    have parts := Prod.mk.inj eq
    exact Prod.ext (add_left_cancel parts.1) (add_left_cancel parts.2)
  intro t mem
  obtain ⟨x,y,supp,inside,num,eq⟩ := decompose mem
  subst t
  have h : Pair (step H) p r (j.1+x) (j.2.1+y) := mem.1.2
  exact ⟨(x,y),⟨supp,inside,num,(lev.test v.seed live supp h.eq).mp h.least,
    balanced.mpr h.eq⟩,rfl⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {t : Multiset G × Multiset G}

omit [AddCommGroup G] in
theorem before_le (le : a ≤ C • U.val) :
    a ≤ (C-1) • U.val + (active U C a).val := by
  rw [Multiset.le_iff_count]
  intro z
  have h := Multiset.count_le_of_le z le
  rw [Multiset.count_add,Multiset.count_nsmul]
  rw [Multiset.count_nsmul] at h
  by_cases inside : z ∈ U
  · have eq := Multiset.count_eq_one_of_mem U.nodup (show z ∈ U.val from inside)
    rw [eq,mul_one] at h ⊢
    by_cases open' : C ≤ a.count z
    · rw [Multiset.count_eq_one_of_mem (active U C a).nodup
        (show z ∈ (active U C a).val from active_mem.mpr ⟨inside,open'⟩)]
      omega
    omega
  rw [Multiset.count_eq_zero_of_notMem (show z ∉ U.val from inside),mul_zero] at h
  omega

theorem weight_le (sub : a ≤ b) (non : Above w 1 b) : w a.sum ≤ w b.sum := by
  obtain ⟨c,eq⟩ := Multiset.le_iff_exists_add.mp sub
  have part : Above w 1 c := fun z hz => non z (by rw [eq]; exact Multiset.mem_add.mpr (Or.inr hz))
  have := part.nonneg
  rw [eq,Multiset.sum_add,map_add]
  omega

def startAt (w : G →+ ℤ) (U : Finset G) (C : ℕ) (L : ℤ) : ℤ :=
  max (L-1) (((C-1:ℕ):ℤ)*(∑ z ∈ U, w z))

theorem Valid.start (v : Valid w U C p L j) (ok : ∀ z ∈ U, 1 ≤ w z ∧ w z ≤ p)
    (lo : startAt w U C L ≤ R) :
    w j.1.sum - ∑ z ∈ active U C j.1, w z ≤ R := by
  have non : Above w 1 ((C-1) • U.val + (active U C j.1).val) := by
    intro z hz
    rcases Multiset.mem_add.mp hz with left|right
    · have h := Multiset.count_pos.mpr left
      rw [Multiset.count_nsmul] at h
      exact (ok z (Multiset.count_pos.mp (Nat.pos_of_mul_pos_left h))).1
    exact (v.seed.ok z right).1
  have bound := weight_le (before_le v.le) non
  rw [Multiset.sum_add,Multiset.sum_nsmul,map_add,map_nsmul,nsmul_eq_mul,sum_val,sum_val,
    map_sum,map_sum] at bound
  simp only [id_eq] at bound
  have := (max_le_iff.mp lo).2
  omega

theorem Valid.budget (v : Valid w U C p L j) (ok : ∀ z ∈ U, 1 ≤ w z ∧ w z ≤ p)
    (lo : startAt w U C L ≤ R) : Budget w (active U C j.1) (offset j) R := by
  have := v.low.above.nonneg
  have := v.start ok lo
  rw [Budget,offset,map_sub]
  omega

theorem fixed_piece (v : Valid w U C p L j) (ok : ∀ z ∈ U, 1 ≤ w z ∧ w z ≤ p)
    (empty : active U C j.1 = ∅) (lo : startAt w U C L ≤ R) :
    piece w U C p L j r ⊆ piece w U C p L j R := by
  intro t mem
  obtain ⟨x,y,supp,_,_,eq⟩ := decompose mem
  have zero : x = 0 := Multiset.eq_zero_of_forall_notMem fun z hz =>
    notMem_empty z (empty ▸ supp z hz)
  have same : t.1 = j.1 := by rw [eq,zero,add_zero]
  obtain ⟨⟨sub,h⟩,key⟩ := mem
  have bound := v.start ok lo
  rw [empty,sum_empty,sub_zero,← same,h.eq] at bound
  refine ⟨⟨sub,h.left,?_,h.live,h.eq,h.least⟩,key⟩
  intro z hz
  exact ⟨(h.right z hz).1,(part_cost h.right.above le_rfl hz).trans bound⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

def degree (H : Type) [Fintype H] (p : ℤ) := p.toNat * Fintype.card H

theorem Level.piece_law [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (common : Common p D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ R)
    (hit : j ∈ Census.frames (step H) U C p ((C:ℤ)*p)) :
    Vanish R D (degree H p+1) (volume (step H) U C p ((C:ℤ)*p) j) := by
  have v := valid ok hit
  have top := (max_le_iff.mp lo).1
  rcases (active U C j.1).eq_empty_or_nonempty with empty|live
  · apply constant_vanish pos (by omega)
    intro r hr
    rw [volume,volume,Set.Subset.antisymm (fixed_piece v ok empty (lo.trans hr))
      (fixed_piece v ok empty (by omega))]
  have eq := fun r (hr : R ≤ r) => lev.bijection v live (top.trans hr)
  refine Vanish.congr ?_ pos (fun r hr => (eq r hr).symm)
  by_cases none : j.2.2 = 0
  · rw [none]
    exact constant_vanish pos (by omega) fun r _ => fixed_negatives ..
  have size : (active U C j.1).card*j.2.2 ≤ degree H p := by
    have bound := lev.area hit
    have eq' : ((degree H p):ℤ) = p*Fintype.card H := by
      rw [degree,Nat.cast_mul,Int.toNat_of_nonneg lev.hp.le]
    rw [← eq',← Nat.cast_mul] at bound
    exact_mod_cast bound
  exact bound_law step_windows lev.positive pos top live (by omega) size
    (fun z hz => (v.seed.ok z hz).1) (lev.periodic v.seed v.low.above common pos) (v.budget ok lo)

theorem Level.total_law [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (common : Common p D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ R) :
    Vanish R D (degree H p+1) (total (step H) U p) := by
  let L := (C:ℤ)*p
  have pieces : Vanish R D (degree H p+1)
      (fun r => ∑ j ∈ (lev.frames U L).toFinset, volume (step H) U C p L j r) := by
    apply sum_vanish pos
    intro j hj
    exact lev.piece_law ok pos common lo ((Set.Finite.mem_toFinset _).mp hj)
  exact pieces.congr pos fun r _ => (lev.sum U L r).symm

theorem Level.total_newton [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (common : Common p D)
    (start : startAt (step H) U C ((C:ℤ)*p) ≤ r) (i : ℕ) :
    total (step H) U p (r+i*D) = expansion D (total (step H) U p) r (degree H p+1) i :=
  (lev.total_law ok pos common le_rfl).newton pos start i

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

def alphabet (H : Type) [Fintype H] (p : ℤ) : Finset (ℤ × H) := Icc 1 p ×ˢ univ

def period (p : ℤ) := (Icc 1 p.toNat).lcm id

def copies (p : ℤ) (d : ℕ) := max 1 (p.toNat*d-1)

def mass (H : Type) [Fintype H] (p : ℤ) := (Fintype.card H:ℤ)*p*(p+1)/2

def beginAt (H : Type) [Fintype H] (p : ℤ) (d : ℕ) :=
  max ((copies p d:ℤ)*p-1) (((copies p d-1:ℕ):ℤ)*mass H p)

theorem alphabet_mem [Fintype H] {g : ℤ × H} :
    g ∈ alphabet H p ↔ 1 ≤ step H g ∧ step H g ≤ p := by
  rw [alphabet,mem_product,mem_Icc,and_iff_left (mem_univ _)]
  rfl

theorem period_pos (p : ℤ) : 0 < period p := by
  apply Nat.pos_of_ne_zero
  rw [period,Finset.lcm_ne_zero_iff]
  exact fun _ hz => Nat.ne_of_gt (mem_Icc.mp hz).1

theorem common_period (p : ℤ) : Common p (period p) := by
  intro z lo hi
  have mem : z.toNat ∈ Icc 1 p.toNat := mem_Icc.mpr ⟨by omega,by omega⟩
  have dvd : z.toNat ∣ period p := dvd_lcm (f := id) mem
  obtain ⟨q,eq⟩ := dvd
  refine ⟨q,?_⟩
  rw [eq,Nat.cast_mul,Int.toNat_of_nonneg (by omega),mul_comm]

theorem make_level (hp : 0 < p) (cap : Cap H d) : Level H d p (copies p d) := by
  refine ⟨cap,hp,by unfold copies; omega,?_⟩
  have e : ((p.toNat*d:ℕ):ℤ) = d*p := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg hp.le,mul_comm]
  unfold copies
  omega

theorem triangle (hp : 0 < p) : 2*(∑ i ∈ Icc 1 p, i) = p*(p+1) := by
  have swap : (∑ i ∈ Icc 1 p, (p+1-i)) = ∑ i ∈ Icc 1 p, i := by
    apply sum_bij (fun i _ => p+1-i)
    · intro i hi
      rw [mem_Icc] at *
      omega
    · intro i _ j _ eq
      omega
    · intro i hi
      exact ⟨p+1-i,by rw [mem_Icc] at *; omega,by omega⟩
    exact fun _ _ => rfl
  have tot : (∑ i ∈ Icc 1 p, (p+1-i)) + (∑ i ∈ Icc 1 p, i) = p*(p+1) := by
    rw [← sum_add_distrib]
    simp only [sub_add_cancel,sum_const,nsmul_eq_mul,Int.card_Icc_of_le 1 p (by omega),add_sub_cancel_right]
  rw [swap,← two_mul] at tot
  exact tot

theorem alphabet_mass [Fintype H] (hp : 0 < p) :
    (∑ z ∈ alphabet H p, step H z) = mass H p := by
  rw [alphabet,sum_product_right]
  change (∑ _ : H, ∑ i ∈ Icc 1 p, i) = _
  rw [sum_const,card_univ,nsmul_eq_mul,mass,mul_assoc,← triangle hp,
    mul_left_comm,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]

theorem begin_eq [Fintype H] (hp : 0 < p) :
    startAt (step H) (alphabet H p) (copies p d) ((copies p d:ℤ)*p) = beginAt H p d := by
  rw [startAt,alphabet_mass hp,beginAt]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

def number (H : Type) [AddCommGroup H] (p r : ℤ) : ℤ :=
  ({t : Multiset (ℤ × H) × Multiset (ℤ × H) | Pair (step H) p r t.1 t.2}.ncard:ℤ)

theorem number_eq [Fintype H] (p : ℤ) : number H p = total (step H) (alphabet H p) p := by
  funext r
  have e : family (step H) (alphabet H p) p r =
      {t : Multiset (ℤ × H) × Multiset (ℤ × H) | Pair (step H) p r t.1 t.2} :=
    Set.ext fun _ => ⟨And.right,fun h => ⟨fun _ hz => alphabet_mem.mpr (h.left _ hz),h⟩⟩
  rw [number,total,e]

theorem number_law [Fintype H] (hp : 0 < p) (cap : Cap H d) :
    Vanish (beginAt H p d) (period p) (degree H p+1) (number H p) := by
  rw [number_eq]
  exact (make_level hp cap).total_law (fun _ hz => alphabet_mem.mp hz)
    (Int.natCast_nonneg _) (common_period p) (begin_eq hp).le

theorem number_newton [Fintype H] (hp : 0 < p) (cap : Cap H d)
    (start : beginAt H p d ≤ r) (t : ℕ) :
    number H p (r+t*(period p:ℤ)) =
      ∑ i ∈ range (degree H p+1), (t.choose i:ℤ) * ((diff (period p))^[i] (number H p)) r :=
  (number_law hp cap).newton (Int.natCast_nonneg _) start t

theorem universal (H : Type) [AddCommGroup H] [Fintype H] (hp : 0 < p)
    (start : beginAt H p (Fintype.card H) ≤ r) (t : ℕ) :
    number H p (r+t*(period p:ℤ)) =
      ∑ i ∈ range (degree H p+1), (t.choose i:ℤ) * ((diff (period p))^[i] (number H p)) r :=
  number_newton hp (cardinal_cap H) start t

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {h h' : ℤ → ℤ} {i : ℕ} {β g : G} {q : ℕ} {test : Multiset G → Prop}

def delta (D : ℤ) (i : ℕ) (h : ℤ → ℤ) (r : ℤ) := ((diff D)^[i] h) r

theorem delta_zero (D : ℤ) (h : ℤ → ℤ) (r : ℤ) : delta D 0 h r = h r := rfl

theorem delta_succ (D : ℤ) (i : ℕ) (h : ℤ → ℤ) (r : ℤ) :
    delta D (i+1) h r = delta D i h (r+D) - delta D i h r := by
  rw [delta,Function.iterate_succ_apply']
  rfl

theorem delta_congr (pos : 0 ≤ D) (eq : ∀ s ≥ r, h s = h' s) :
    delta D i h r = delta D i h' r := by
  induction i generalizing r with
  | zero => exact eq r le_rfl
  | succ i ih =>
    rw [delta_succ,delta_succ,ih eq,ih (fun s hs => eq s (by omega))]

theorem delta_add (D : ℤ) (i : ℕ) (h h' : ℤ → ℤ) (r : ℤ) :
    delta D i (fun t => h t+h' t) r = delta D i h r + delta D i h' r := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    rw [delta_succ,delta_succ,delta_succ,ih,ih]
    abel

theorem delta_sum {α : Type} (D : ℤ) (i : ℕ) (U : Finset α) (h : α → ℤ → ℤ) (r : ℤ) :
    delta D i (fun t => ∑ z ∈ U, h z t) r = ∑ z ∈ U, delta D i (h z) r := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    simp only [delta_succ,ih,sum_sub_distrib]

theorem delta_recur (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hg : g ∈ S) (step : w (q • g) = D) (positive : 0 ≤ D) (top : L-1 ≤ r)
    (ok : Moves w L test (q • g)) (i k : ℕ) (β : G) :
    delta D (i+1) (count w S L k β test) r =
      (∑ j ∈ range (k*q), delta D i (count w (S.erase g) L k (β-k • (q • g)+j • g) test) r) +
      ∑ c ∈ (windows finite L D k).erase 0, delta D i (cutCount w S L k β test (q • g) c) r := by
  have e : ∀ s ≥ r, diff D (count w S L k β test) s =
      (∑ j ∈ range (k*q), count w (S.erase g) L k (β-k • (q • g)+j • g) test s) +
      ∑ c ∈ (windows finite L D k).erase 0, cutCount w S L k β test (q • g) c s :=
    fun _ hs => recurrence finite pos hl hg step positive (top.trans hs) ok k β
  rw [show delta D (i+1) (count w S L k β test) r =
      delta D i (diff D (count w S L k β test)) r from rfl,
    delta_congr positive e,delta_add,delta_sum,delta_sum]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {h : ℤ → ℤ} {i : ℕ} {β g : G} {q : ℕ} {test : Multiset G → Prop}

theorem Vanish.delta_eq (ok : Vanish R D i h) (lo : R ≤ r) : delta D i h r = 0 := by
  induction i generalizing h with
  | zero =>
    rw [Vanish] at ok
    exact ok r lo
  | succ i ih => exact ih ok

theorem delta_nonneg (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (positive : 0 ≤ D) (top : L-1 ≤ r) (per : Periodic w S L D test)
    (budget : Budget w S β r) (i k : ℕ) :
    0 ≤ delta D i (count w S L k β test) r := by
  induction i generalizing S k β test with
  | zero => exact Int.natCast_nonneg _
  | succ i ih =>
    rcases S.eq_empty_or_nonempty with empty|live
    · subst S
      have le : w β ≤ r := by simpa only [Budget,sum_empty,sub_zero] using budget
      have done : Vanish r D (i+1) (count w ∅ L k β test) :=
        constant_vanish positive (by omega)
          (fun s hs => fixed_positives hl k test (by omega) (le.trans hs))
      exact (done.delta_eq le_rfl).ge
    obtain ⟨g,hg⟩ := live
    obtain ⟨q,step,ok⟩ := per g hg
    rw [delta_recur finite pos hl hg step positive top ok]
    apply add_nonneg
    · apply sum_nonneg
      intro j hj
      exact ih (fun z hz => pos z (mem_erase.mp hz).2) (fun z hz => per z (mem_erase.mp hz).2)
        (budget.erase hg (pos g hg) (mem_range.mp hj)) k
    apply sum_nonneg
    intro c hc
    have low := ((mem_windows finite hl).mp (mem_erase.mp hc).2).1.above
    exact ih pos (per.fix low) (budget.cut (step.symm ▸ positive) hl low k) _

theorem delta_strict (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (positive : 0 ≤ D) (top : L-1 ≤ r) (per : Periodic w S L D test)
    (budget : Budget w S β r) (hg : g ∈ S) (step : w (q • g) = D) (ok : Moves w L test (q • g))
    (branch : (∃ j < k*q, 0 < delta D i
        (count w (S.erase g) L k (β-k • (q • g)+j • g) test) r) ∨
      (∃ c ∈ (windows finite L D k).erase 0, 0 < delta D i
        (cutCount w S L k β test (q • g) c) r)) :
    0 < delta D (i+1) (count w S L k β test) r := by
  rw [delta_recur finite pos hl hg step positive top ok]
  have left (j) (hj : j ∈ range (k*q)) := delta_nonneg finite
    (fun z hz => pos z (mem_erase.mp hz).2) hl positive top
    (fun z hz => per z (mem_erase.mp hz).2)
    (budget.erase hg (pos g hg) (mem_range.mp hj)) i k
  have right (c) (hc : c ∈ (windows finite L D k).erase 0) :
      0 ≤ delta D i (cutCount w S L k β test (q • g) c) r := by
    have low := ((mem_windows finite hl).mp (mem_erase.mp hc).2).1.above
    exact delta_nonneg finite pos hl positive top (per.fix low)
      (budget.cut (step.symm ▸ positive) hl low k) i _
  rcases branch with ⟨j,lt,yes⟩ | ⟨c,hc,yes⟩
  · exact add_pos_of_pos_of_nonneg (sum_pos' left ⟨j,mem_range.mpr lt,yes⟩) (sum_nonneg right)
  exact add_pos_of_nonneg_of_pos (sum_nonneg left) (sum_pos' right ⟨c,hc,yes⟩)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {i : ℕ} {β g : G} {q : ℕ} {test : Multiset G → Prop}

theorem count_pos (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hit : (sectionSet w S L k β test r).Nonempty) : 0 < count w S L k β test r :=
  Int.natCast_pos.mpr ((Set.ncard_pos (section_finite finite pos hl k β test r)).mpr hit)

theorem final_branch (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hg : g ∈ S) (positive : 0 < D) (top : L-1 ≤ r) (per : Periodic w S L D test)
    (budget : Budget w S β r) (single : ∀ y, test {y}) (last : S = {g})
    (lo : L ≤ w β) : 0 < delta D 1 (count w S L 1 β test) r := by
  obtain ⟨q,step,ok⟩ := per g hg
  have live : 0 < q := by
    by_contra! small
    rw [show q = 0 by omega,zero_smul,map_zero] at step
    omega
  have cost : w g ≤ D := by
    rw [← step,map_nsmul,nsmul_eq_mul]
    exact le_mul_of_one_le_left (pos g hg).le (by omega)
  have bound : w β - w g ≤ r := by simpa only [Budget,last,sum_singleton] using budget
  apply delta_strict finite pos hl positive.le top per budget hg step ok (i := 0)
  by_cases fit : L ≤ w β - w g
  · left
    refine ⟨q-1,by omega,?_⟩
    have bal : β-1 • (q • g)+(q-1) • g = β-g := by
      rw [one_smul,show q • g = (q-1) • g+g from by rw [← succ_nsmul,Nat.sub_add_cancel live]]
      abel
    rw [delta_zero,bal]
    apply count_pos finite (fun z hz => pos z (mem_erase.mp hz).2) hl
    refine ⟨(0,{β-g}),fun _ h => (Multiset.notMem_zero _ h).elim,?_,by simp,single _,by simp⟩
    intro z hz
    rw [Multiset.mem_singleton.mp hz,map_sub]
    exact ⟨fit,bound⟩
  right
  have low : Inside w L (L+D-1) {β} := by
    intro z hz
    rw [Multiset.mem_singleton.mp hz]
    omega
  have mem : ({β} : Multiset G) ∈ (windows finite L D 1).erase 0 :=
    mem_erase.mpr ⟨by simp,(mem_windows finite hl).mpr ⟨low,by simp⟩⟩
  refine ⟨_,mem,?_⟩
  rw [delta_zero,cutCount,Multiset.card_singleton,Nat.sub_self,zero_smul,Multiset.sum_singleton,
    sub_self,sub_zero]
  apply count_pos finite pos hl
  exact ⟨(0,0),fun _ h => (Multiset.notMem_zero _ h).elim,fun _ h =>
    (Multiset.notMem_zero _ h).elim,rfl,by simpa only [add_zero] using single β,by simp⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {β g : G} {test : Multiset G → Prop}

theorem delta_witness (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hg : g ∈ S) (positive : 0 < D) (top : L-1 ≤ r) (per : Periodic w S L D test)
    (budget : Budget w S β r) (single : ∀ y, test {y})
    (low : L ≤ w β - (∑ z ∈ S, w z) + w g) :
    0 < delta D S.card (count w S L 1 β test) r := by
  induction S using Finset.strongInductionOn generalizing β with
  | _ S ih =>
    by_cases last : S = {g}
    · have size : S.card = 1 := by rw [last,card_singleton]
      rw [size]
      rw [last,sum_singleton,sub_add_cancel] at low
      exact final_branch finite pos hl hg positive top per budget single last low
    obtain ⟨z,hz,out⟩ := not_subset.mp (show ¬ S ⊆ {g} from
      fun sub => last (Subset.antisymm sub (singleton_subset_iff.mpr hg)))
    have ne : g ≠ z := fun e => out (mem_singleton.mpr e.symm)
    obtain ⟨q,step,ok⟩ := per z hz
    have live : 0 < q := by
      by_contra! small
      rw [show q = 0 by omega,zero_smul,map_zero] at step
      omega
    have card := card_erase_add_one hz
    rw [← card]
    apply delta_strict finite pos hl positive.le top per budget hz step ok
    left
    refine ⟨q-1,by omega,?_⟩
    have bal : β-1 • (q • z)+(q-1) • z = β-z := by
      rw [one_smul,show q • z = (q-1) • z+z from by rw [← succ_nsmul,Nat.sub_add_cancel live]]
      abel
    rw [bal]
    have eq : w (β-z) - ∑ t ∈ S.erase z, w t = w β - ∑ t ∈ S, w t := by
      rw [map_sub,← add_sum_erase _ _ hz]
      abel
    exact ih _ (erase_ssubset hz) (fun t ht => pos t (mem_erase.mp ht).2)
      (mem_erase.mpr ⟨ne,hg⟩) (fun t ht => per t (mem_erase.mp ht).2)
      (by rw [Budget,eq]; exact budget) (by rw [eq]; exact low)

theorem guard_singleton (P : G → Prop) (z : G) : Guard P {z} := by
  intro a b eq _ _
  have e := congrArg Multiset.card eq
  rw [Multiset.card_singleton,Multiset.card_add] at e
  rw [← Multiset.card_eq_zero,← Multiset.card_eq_zero]
  omega

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

theorem Level.delta_volume (lev : Level H d p C)
    (v : Valid (step H) U C p ((C:ℤ)*p) j) (live : (active U C j.1).Nonempty)
    (pos : 0 ≤ D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r) (i : ℕ) :
    delta D i (volume (step H) U C p ((C:ℤ)*p) j) r =
    delta D i (count (step H) (active U C j.1) ((C:ℤ)*p) j.2.2 (offset j)
        (fun b => Guard (Extend (active U C j.1) j.1) (j.2.1+b))) r := by
  have top := (max_le_iff.mp lo).1
  exact delta_congr pos fun _ hs => lev.bijection v live (top.trans hs)

theorem Level.nonneg [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (common : Common p D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (hit : j ∈ Census.frames (step H) U C p ((C:ℤ)*p)) (i : ℕ) :
    0 ≤ delta D i (volume (step H) U C p ((C:ℤ)*p) j) r := by
  have v := valid ok hit
  rcases (active U C j.1).eq_empty_or_nonempty with empty|live
  · cases i with
    | zero => exact Int.natCast_nonneg _
    | succ i =>
      have done : Vanish r D (i+1) (volume (step H) U C p ((C:ℤ)*p) j) := by
        apply constant_vanish pos (by omega)
        intro s hs
        rw [volume,volume,Set.Subset.antisymm (fixed_piece v ok empty (lo.trans hs))
          (fixed_piece v ok empty (by omega))]
      exact (done.delta_eq le_rfl).ge
  rw [lev.delta_volume v live pos lo]
  exact delta_nonneg step_windows (fun z hz => (v.seed.ok z hz).1) lev.positive pos
    (max_le_iff.mp lo).1 (lev.periodic v.seed v.low.above common pos) (v.budget ok lo) _ _

theorem Level.delta_total [Fintype H] (lev : Level H d p C)
    (U : Finset (ℤ × H)) (r : ℤ) (pos : 0 ≤ D) (i : ℕ) :
    delta D i (total (step H) U p) r =
      ∑ j ∈ (lev.frames U ((C:ℤ)*p)).toFinset,
        delta D i (volume (step H) U C p ((C:ℤ)*p) j) r := by
  rw [delta_congr (h' := fun s => ∑ j ∈ (lev.frames U ((C:ℤ)*p)).toFinset,
    volume (step H) U C p ((C:ℤ)*p) j s) pos (fun s _ => lev.sum U _ s),delta_sum]

theorem number_positive [Fintype H] (hp : 0 < p) (cap : Cap H d)
    (start : beginAt H p d ≤ r) (i : ℕ) :
    0 ≤ delta (period p) i (number H p) r := by
  have lev := make_level hp cap
  rw [number_eq,lev.delta_total _ _ (Int.natCast_nonneg _)]
  apply sum_nonneg
  intro j hj
  exact lev.nonneg (fun _ hz => alphabet_mem.mp hz) (Int.natCast_nonneg _) (common_period p)
    ((begin_eq hp).le.trans start) ((Set.Finite.mem_toFinset _).mp hj) i

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {t : Multiset G × Multiset G}

def filled (U : Finset G) (C : ℕ) : Frame G := (C • U.val,0,1)

omit [AddCommGroup G] in
theorem filled_active (U : Finset G) (C : ℕ) : active U C (filled U C).1 = U := by
  ext z
  rw [active_mem]
  refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
  change C ≤ (C • U.val).count z
  rw [Multiset.count_nsmul,Multiset.count_eq_one_of_mem U.nodup hz,mul_one]

theorem filled_sum (w : G →+ ℤ) (U : Finset G) (C : ℕ) :
    w (filled U C).1.sum = (C:ℤ)*∑ z ∈ U, w z := by
  change w (C • U.val).sum = _
  rw [Multiset.sum_nsmul,map_nsmul,nsmul_eq_mul,sum_val,map_sum]
  rfl

theorem filled_cost (ok : ∀ z ∈ U, 1 ≤ w z ∧ w z ≤ p) {g : G} (hg : g ∈ U)
    (wg : w g = p) (hc : 0 < C) :
    (C:ℤ)*p ≤ w (filled U C).1.sum - (∑ z ∈ U, w z) + w g ∧
    (C:ℤ)*p ≤ w (filled U C).1.sum := by
  have ge := single_le_sum (f := fun z => w z)
    (fun z hz => (by decide : (0:ℤ) ≤ 1).trans (ok z hz).1) hg
  rw [wg] at ge
  rw [filled_sum,wg]
  exact ⟨by nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ C-1) (sub_nonneg.mpr ge)],
    mul_le_mul_of_nonneg_left ge (by omega)⟩

theorem filled_hit (ok : ∀ z ∈ U, 1 ≤ w z ∧ w z ≤ p) {g : G} (hg : g ∈ U)
    (wg : w g = p) (hc : 0 < C) (hl : 1 ≤ (C:ℤ)*p) :
    filled U C ∈ frames w U C p ((C:ℤ)*p) := by
  let m := (filled U C).1
  have supp : Supported U m := by
    intro z hz
    have h : 0 < (C • U.val).count z := Multiset.count_pos.mpr hz
    rw [Multiset.count_nsmul] at h
    exact Multiset.count_pos.mp (Nat.pos_of_mul_pos_left h)
  have hi : (C:ℤ)*p ≤ w m.sum := (filled_cost ok hg wg hc).2
  have inside : Inside w ((C:ℤ)*p) (w m.sum) {m.sum} := by
    intro z hz
    rw [Multiset.mem_singleton.mp hz]
    exact ⟨hi,le_rfl⟩
  have low : Inside w 1 ((C:ℤ)*p-1) 0 := fun _ hz => (Multiset.notMem_zero _ hz).elim
  have least : Minimal m {m.sum} := by
    intro u le _
    obtain ⟨v,eq⟩ := Multiset.le_iff_exists_add.mp le
    rcases guard_singleton (fun _ => True) m.sum u v eq trivial trivial with zero | all'
    · exact Or.inl zero
    rw [all',add_zero] at eq
    exact Or.inr eq.symm
  have key := restore low inside
  rw [zero_add] at key
  refine ⟨w m.sum,(m,{m.sum}),⟨supp,supp.inside ok,fun z hz =>
    ⟨hl.trans (inside z hz).1,(inside z hz).2⟩,by simp,by simp,least⟩,tag_eq.mpr ⟨?_,key.1,?_⟩⟩
  · change clip U C (C • U.val) = C • U.val
    rw [clip,← Multiset.inf_eq_inter,inf_idem]
  change (upper w ((C:ℤ)*p) {m.sum}).card = 1
  rw [key.2,Multiset.card_singleton]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

theorem Level.filled_delta [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    {g : ℤ × H} (hg : g ∈ U) (wg : step H g = p)
    (pos : 0 < D) (common : Common p D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r) :
    0 < delta D U.card (volume (step H) U C p ((C:ℤ)*p) (filled U C)) r := by
  have v := valid ok (filled_hit ok hg wg lev.hc lev.positive)
  have mem : g ∈ active U C (filled U C).1 := by rwa [filled_active]
  rw [lev.delta_volume v ⟨_,mem⟩ pos.le lo]
  have size := congrArg Finset.card (filled_active U C)
  conv => rhs; arg 2; rw [← size]
  refine delta_witness step_windows (fun z hz => (v.seed.ok z hz).1) lev.positive mem pos
    (max_le_iff.mp lo).1 (lev.periodic v.seed v.low.above common pos.le) (v.budget ok lo) ?_ ?_
  · intro y
    change Guard _ (0+{y})
    rw [zero_add]
    exact guard_singleton _ y
  rw [offset,filled_active,show (filled U C).2.1 = 0 from rfl,Multiset.sum_zero,sub_zero]
  exact (filled_cost ok hg wg lev.hc).1

theorem Level.strict [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    {g : ℤ × H} (hg : g ∈ U) (wg : step H g = p)
    (pos : 0 < D) (common : Common p D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r) :
    0 < delta D U.card (total (step H) U p) r := by
  rw [lev.delta_total U r pos.le]
  refine sum_pos' (fun _ hj => lev.nonneg ok pos.le common lo
    ((Set.Finite.mem_toFinset _).mp hj) _) ⟨filled U C,?_,lev.filled_delta ok hg wg pos common lo⟩
  exact (Set.Finite.mem_toFinset _).mpr (filled_hit ok hg wg lev.hc lev.positive)

theorem alphabet_size (H : Type) [Fintype H] (p : ℤ) :
    (alphabet H p).card = degree H p := by
  rw [alphabet,card_product,card_univ,Int.card_Icc,add_sub_cancel_right,degree]

theorem exact_degree [Fintype H] (hp : 0 < p) (cap : Cap H d) (lo : beginAt H p d ≤ r) :
    0 < delta (period p) (degree H p) (number H p) r ∧
    delta (period p) (degree H p+1) (number H p) r = 0 := by
  refine ⟨?_,(number_law hp cap).delta_eq lo⟩
  rw [number_eq,← alphabet_size]
  have hg : (p,(0:H)) ∈ alphabet H p := alphabet_mem.mpr ⟨hp,le_rfl⟩
  exact (make_level hp cap).strict (fun _ hz => alphabet_mem.mp hz) hg rfl
    (Int.natCast_pos.mpr (period_pos p)) (common_period p) ((begin_eq hp).le.trans lo)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

omit [AddCommGroup G] in
theorem Supported.join (aok : Supported S a) (bok : Supported S b) : Supported S (a+b) :=
  fun z hz => (Multiset.mem_add.mp hz).elim (aok z) (bok z)

omit [AddCommGroup G] in
theorem no_entries (S : Finset G) : Supported S 0 := fun _ hz => (Multiset.notMem_zero _ hz).elim

def generated (S : Finset G) : AddSubgroup G :=
  { add_mem' := by
      rintro x y ⟨a,b,sa,sb,rfl⟩ ⟨u,v,su,sv,rfl⟩
      exact ⟨a+u,b+v,sa.join su,sb.join sv,by rw [Multiset.sum_add,Multiset.sum_add]; abel⟩
    carrier := {z | ∃ a b, Supported S a ∧ Supported S b ∧ z = a.sum-b.sum}
    zero_mem' := ⟨0,0,no_entries S,no_entries S,by simp⟩
    neg_mem' := by
      rintro x ⟨a,b,sa,sb,rfl⟩
      exact ⟨b,a,sb,sa,neg_sub ..⟩
  }

abbrev Residues (S : Finset G) := G ⧸ generated S

def residue (S : Finset G) : G →+ Residues S := QuotientAddGroup.mk' _

theorem onto (S : Finset G) : Function.Surjective (residue S) :=
  QuotientAddGroup.mk'_surjective _

theorem kernel {z : G} :
    residue S z = 0 ↔ ∃ u v, Supported S u ∧ Supported S v ∧ z = u.sum-v.sum :=
  QuotientAddGroup.eq_zero_iff _

theorem Supported.vanish (supp : Supported S a) : residue S a.sum = 0 :=
  kernel.mpr ⟨a,0,supp,no_entries S,by simp⟩

theorem residue_zero (hg : g ∈ S) : residue S g = 0 :=
  kernel.mpr ⟨{g},0,fun z hz => (Multiset.mem_singleton.mp hz).symm ▸ hg,no_entries S,by simp⟩

theorem finite_residues [Fintype H] {U : Finset (ℤ × H)} {z : ℤ × H}
    (hz : z ∈ U) (pos : 0 < z.1) : Finite (Residues U) := by
  obtain ⟨inst,_⟩ := (line pos).size (surject z)
  have incl : AddSubgroup.zmultiples z ≤ (residue U).ker := by
    intro u hu
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    rw [AddMonoidHom.mem_ker,map_zsmul,residue_zero hz,smul_zero]
  let φ := QuotientAddGroup.lift _ (residue U) incl
  apply Finite.of_surjective φ
  intro x
  obtain ⟨y,rfl⟩ := onto U x
  exact ⟨project z y,rfl⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

def davenport (Q : Type) [AddCommGroup Q] : ℕ := sSup {n | Attained Q n}

theorem one_attained (Q : Type) [AddCommGroup Q] : Attained Q 1 := by
  have h : Avoids (fun _ : ℕ => (0:Q)) ∅ := by
    intro t sub live _
    exact live.ne_empty (subset_empty.mp sub)
  exact complete h

theorem bounded (Q : Type) [AddCommGroup Q] [Finite Q] : BddAbove {n | Attained Q n} := by
  let _ := Fintype.ofFinite Q
  refine ⟨Fintype.card Q,?_⟩
  rintro n ⟨I,t,f,h,rfl⟩
  exact h.finite

theorem davenport_attained (Q : Type) [AddCommGroup Q] [Finite Q] :
    Attained Q (davenport Q) := Nat.sSup_mem ⟨1,one_attained Q⟩ (bounded Q)

theorem davenport_pos (Q : Type) [AddCommGroup Q] [Finite Q] : 0 < davenport Q :=
  le_csSup (bounded Q) (one_attained Q)

theorem davenport_cap (Q : Type) [AddCommGroup Q] [Finite Q] : Cap Q (davenport Q) :=
  fun I t f atom => le_csSup (bounded Q) ⟨I,t,f,atom,rfl⟩

def score (S : Finset G) := S.card + davenport (Residues S) - 1

def supports (U : Finset G) := U.powerset.filter Finset.Nonempty

def rank (U : Finset G) := (supports U).sup score

omit [AddCommGroup G] in
theorem support_iff : S ∈ supports U ↔ S ⊆ U ∧ S.Nonempty := by
  rw [supports,mem_filter,mem_powerset]

theorem score_le (sub : S ⊆ U) (live : S.Nonempty) : score S ≤ rank U :=
  le_sup (support_iff.mpr ⟨sub,live⟩)

theorem best (live : U.Nonempty) : ∃ S ⊆ U, S.Nonempty ∧ rank U = score S := by
  have mem : U ∈ supports U := support_iff.mpr ⟨Subset.rfl,live⟩
  obtain ⟨S,hit,eq⟩ := exists_mem_eq_sup _ ⟨_,mem⟩ score
  exact ⟨S,(support_iff.mp hit).1,(support_iff.mp hit).2,eq⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

theorem extend_intro {y : G} (sub : a ≤ b) (supp : Supported S c) (eq : y = a.sum+c.sum) :
    Extend S b y :=
  ⟨c,supp,a+c,add_le_add_left sub _,(Multiset.sum_add ..).trans eq.symm⟩

theorem Extend.zero {y : G} (ok : Extend S a y) (all' : Supported S a) : residue S y = 0 := by
  obtain ⟨c,sc,u,sub,rfl⟩ := ok
  exact Supported.vanish (a := u) (fun z hz => all'.join sc z (Multiset.mem_of_le sub hz))

variable {M X Y Z : Multiset (ℤ × H)} {V : Finset (ℤ × H)} {t t' : ℤ × H}

theorem Level.add_supported (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (tall : (C:ℤ)*p ≤ step H t) (sub : Supported V X) :
    Extend V M (t+X.sum) ↔ Extend V M t := by
  induction X using Multiset.induction_on with
  | empty => rw [Multiset.sum_zero,add_zero]
  | @cons g X ih =>
    have hg := sub g (Multiset.mem_cons_self ..)
    have sx : Supported V X := fun z hz => sub z (Multiset.mem_cons_of_mem hz)
    have non := (sx.inside seed.ok).above.nonneg
    have pos : 0 < g.1 := (seed.ok g hg).1
    rw [Multiset.sum_cons,add_comm g X.sum,← add_assoc]
    refine Iff.trans (lev.stable seed hg ?_) (ih sx)
    constructor
    · rw [map_add,(line (g := g) pos).vanish,add_zero]
    have := (seed.ok g hg).1
    rw [map_add,map_add]
    omega

theorem Level.high (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (tall : (C:ℤ)*p ≤ step H t) (sub : X ≤ M) (eq : residue V t = residue V X.sum) :
    Extend V M t := by
  obtain ⟨u,v,su,sv,e⟩ := kernel.mp (show residue V (t-X.sum) = 0 by rw [map_sub,eq,sub_self])
  apply (lev.add_supported seed tall sv).mp
  apply extend_intro sub su
  rw [show t = u.sum-v.sum+X.sum from sub_eq_iff_eq_add.mp e]
  abel

theorem Level.image (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (ok : Extend V M t) :
    ∃ X ≤ M, residue V X.sum = residue V t := by
  obtain ⟨g,hg⟩ := live
  have pos : 0 < g.1 := (seed.ok g hg).1
  obtain ⟨E,ee⟩ := entries_of M
  have eq : entries Prod.fst E = M+0 := by rw [ee,add_zero]
  obtain ⟨u,sub,proj,_⟩ := (lev.lower seed hg eq (no_entries V) t).mp ok
  refine ⟨entries Prod.fst u,by rw [← ee]; exact entries_mono sub _,?_⟩
  rw [entries_sum,← sub_eq_zero,← map_sub]
  obtain ⟨j,ej⟩ := ((line pos).kernel ((∑ i ∈ u, i.1)-t)).mp (by rw [map_sub,proj,sub_self])
  rw [ej,map_zsmul,residue_zero hg,smul_zero]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

theorem Above.sum_big (big : Above w L a) (hl : 1 ≤ L) (live : a ≠ 0) :
    L ≤ w a.sum := by
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero live
  exact (big z hz).trans (part_cost big hl hz)

theorem Above.restrict (big : Above w L a) (sub : b ≤ a) : Above w L b :=
  fun z hz => big z (Multiset.mem_of_le sub hz)

def Unsplit (π : G →+ Q) (b : Multiset G) : Prop :=
  ∀ u v, b = u+v → u ≠ 0 → v ≠ 0 → π u.sum ≠ 0

theorem Unsplit.shorter (no : Unsplit π b) (cap : Cap Q d) : b.card ≤ d := by
  by_cases null : b = 0
  · simp [null]
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero null
  obtain ⟨a,eq⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨A,ea⟩ := entries_of a
  have free : Avoids (fun i => π i.1) A := by
    intro T sub live zero
    have le := entries_mono sub Prod.fst
    rw [ea] at le
    obtain ⟨v,ev⟩ := Multiset.le_iff_exists_add.mp le
    apply no (entries Prod.fst T) (z ::ₘ v) (by rw [eq,ev,Multiset.add_cons])
      (mt entries_zero.mp live.ne_empty) Multiset.cons_ne_zero
    rw [entries_sum,map_sum]
    exact zero
  rw [eq,Multiset.card_cons,← ea,entries_size]
  exact short cap free

variable {M X Y Z : Multiset (ℤ × H)} {V : Finset (ℤ × H)} {t t' : ℤ × H}

theorem Level.unsplit (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (sub : Supported V X) (big : Above (step H) ((C:ℤ)*p) Y)
    (h : Pair (step H) p r (M+X) (Z+Y)) :
    Unsplit (residue V) Y := by
  intro a b eq non empty zero
  have topa := big.restrict (show a ≤ Y by rw [eq]; exact Multiset.le_add_right ..)
  have topb := big.restrict (show b ≤ Y by rw [eq]; exact Multiset.le_add_left ..)
  have left := topa.sum_big lev.positive non
  have right := topb.sum_big lev.positive empty
  have rem := (h.right.above.restrict (Multiset.le_add_right ..)).nonneg
  have balance := congrArg (residue V) h.eq
  rw [eq,Multiset.sum_add,Multiset.sum_add,Multiset.sum_add,
    map_add,map_add,map_add,sub.vanish,zero,add_zero,zero_add] at balance
  have low := lev.high seed left (Multiset.zero_le M) (by rw [zero,Multiset.sum_zero,map_zero])
  have high := lev.high seed (t := (Z+b).sum) (by rw [Multiset.sum_add,map_add]; omega)
    le_rfl (by rw [Multiset.sum_add,map_add]; exact balance.symm)
  have guard := (lev.test seed live sub h.eq).mp h.least
  rcases guard a (Z+b) (by rw [eq,add_left_comm]) low high with u|v
  · exact non u
  have e := congrArg Multiset.card v
  rw [Multiset.card_add,Multiset.card_zero] at e
  exact empty (Multiset.card_eq_zero.mp (by omega))

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

def Stride (w : G →+ ℤ) (S : Finset G) (D : ℤ) : Prop :=
  ∀ z ∈ S, ∃ q : ℕ, w (q • z) = D

def stride (w : G →+ ℤ) (U : Finset G) := U.lcm fun v => (w v).toNat

theorem stride_pos (pos : ∀ z ∈ U, 0 < w z) : 0 < stride w U := by
  apply Nat.pos_of_ne_zero
  rw [stride,Finset.lcm_ne_zero_iff]
  intro z hz
  have := pos z hz
  omega

theorem stride_ok (pos : ∀ z ∈ U, 0 < w z) : Stride w U (stride w U) := by
  intro z hz
  have dvd : (w z).toNat ∣ stride w U := dvd_lcm (f := fun t => (w t).toNat) hz
  obtain ⟨q,eq⟩ := dvd
  exact ⟨q,by rw [eq,Nat.cast_mul,Int.toNat_of_nonneg (pos z hz).le,
    map_nsmul,nsmul_eq_mul,mul_comm]⟩

theorem Stride.restrict (div : Stride w U D) (sub : S ⊆ U) : Stride w S D :=
  fun z hz => div z (sub hz)

theorem Stride.lo (div : Stride w U D) (pos : 0 < D) (hg : g ∈ U) (wg : 0 < w g) :
    w g ≤ D := by
  obtain ⟨q,eq⟩ := div g hg
  have live : 0 < q := by
    by_contra! small
    rw [show q = 0 by omega,zero_smul,map_zero] at eq
    omega
  rw [← eq,map_nsmul,nsmul_eq_mul]
  exact le_mul_of_one_le_left wg.le (by omega)

theorem residue_window (hg : g ∈ S) (wg : 0 < w g) (le : w g ≤ D) (L : ℤ)
    (a : Residues S) : ∃ y, residue S y = a ∧ Inside w L (L+D-1) {y} := by
  obtain ⟨z,rfl⟩ := onto S a
  let t := (w z-L)/w g
  refine ⟨z-t • g,by rw [map_sub,map_zsmul,residue_zero hg,smul_zero,sub_zero],?_⟩
  intro v hv
  rw [Multiset.mem_singleton.mp hv,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm t]
  have := Int.emod_add_mul_ediv (w z-L) (w g)
  have := Int.emod_nonneg (w z-L) wg.ne'
  have := Int.emod_lt_of_pos (w z-L) wg
  unfold t
  omega

variable {M X Y Z : Multiset (ℤ × H)} {V : Finset (ℤ × H)} {t t' : ℤ × H}

theorem Level.stride (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (small : Above (step H) 1 Y) (div : Stride (step H) V D) (pos : 0 ≤ D) :
    Periodic (step H) V ((C:ℤ)*p) D (fun b => Guard (Extend V M) (Y+b)) := by
  intro g hg
  obtain ⟨q,weight⟩ := div g hg
  have wg : 0 < g.1 := (seed.ok g hg).1
  refine ⟨q,weight,guard_move (by rwa [weight]) lev.positive small ?_⟩
  intro z hz
  apply lev.stable seed hg
  constructor
  · rw [map_add,map_nsmul,(line (g := g) wg).vanish,smul_zero,add_zero]
  rw [map_add,weight]
  omega

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

omit [AddCommGroup G] in
theorem active_sub (U : Finset G) (C : ℕ) (a : Multiset G) : active U C a ⊆ U :=
  fun _ hz => (active_mem.mp hz).1

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

theorem Level.max_large [Fintype H] (lev : Level H d p C)
    (v : Valid (step H) U C p ((C:ℤ)*p) j) (live : (active U C j.1).Nonempty)
    (hit : j ∈ Census.frames (step H) U C p ((C:ℤ)*p)) :
    j.2.2 ≤ davenport (Residues (active U C j.1)) := by
  obtain ⟨g,hg⟩ := live
  have _ := finite_residues hg (show 0 < g.1 from (v.seed.ok g hg).1)
  obtain ⟨s,t,mem⟩ := hit
  obtain ⟨x,y,supp,inside,num,eq⟩ := decompose mem
  subst t
  have h : Pair (step H) p s (j.1+x) (j.2.1+y) := mem.1.2
  rw [← num]
  exact (lev.unsplit v.seed ⟨_,hg⟩ supp inside.above h).shorter (davenport_cap _)

theorem Level.piece_rank [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ R)
    (hit : j ∈ Census.frames (step H) U C p ((C:ℤ)*p)) :
    Vanish R D (rank U+1) (volume (step H) U C p ((C:ℤ)*p) j) ∧
    ∀ i, 0 ≤ delta D i (volume (step H) U C p ((C:ℤ)*p) j) R := by
  have v := valid ok hit
  have top := (max_le_iff.mp lo).1
  rcases (active U C j.1).eq_empty_or_nonempty with empty|live
  · have fixed {m : ℕ} (le : 1 ≤ m) : Vanish R D m (volume (step H) U C p ((C:ℤ)*p) j) := by
      apply constant_vanish pos le
      intro s hs
      rw [volume,volume,Set.Subset.antisymm (fixed_piece v ok empty (lo.trans hs))
        (fixed_piece v ok empty (by omega))]
    refine ⟨fixed (by omega),?_⟩
    intro i
    cases i with
    | zero => exact Int.natCast_nonneg _
    | succ i => exact ((fixed (m := i+1) (by omega)).delta_eq le_rfl).ge
  have sub := active_sub U C j.1
  have per := lev.stride v.seed v.low.above (div.restrict sub) pos
  have budget := v.budget ok lo
  have size : (active U C j.1).card+j.2.2 ≤ rank U+1 := by
    have le := score_le sub live
    have := lev.max_large v live hit
    unfold score at le
    omega
  have positive : ∀ z ∈ active U C j.1, 0 < step H z := fun z hz => (v.seed.ok z hz).1
  constructor
  · exact (law step_windows lev.positive pos top (by omega) size positive per budget).congr pos
      (fun _ hs => (lev.bijection v live (top.trans hs)).symm)
  intro i
  rw [lev.delta_volume v live pos lo]
  exact delta_nonneg step_windows positive lev.positive pos top per budget i _

theorem Level.rank_law [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ R) :
    Vanish R D (rank U+1) (total (step H) U p) := by
  let L := (C:ℤ)*p
  have pieces : Vanish R D (rank U+1)
      (fun r => ∑ j ∈ (lev.frames U L).toFinset, volume (step H) U C p L j r) := by
    apply sum_vanish pos
    intro j hj
    exact (lev.piece_rank ok pos div lo ((Set.Finite.mem_toFinset _).mp hj)).1
  exact pieces.congr pos fun r _ => (lev.sum U L r).symm

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {V : Finset G} {q : ℕ} {test : Multiset G → Prop}

theorem push_window (pos : 0 < w g) (le : w g ≤ D) (small : w β < L+D) :
    ∃ n : ℕ, Inside w L (L+D-1) {β+n • g} := by
  by_cases high : L ≤ w β
  · refine ⟨0,?_⟩
    intro z hz
    rw [Multiset.mem_singleton.mp hz,zero_smul,add_zero]
    omega
  let t := (L-w β-1)/w g
  have ht : 0 ≤ t := Int.ediv_nonneg (by omega) pos.le
  refine ⟨(t+1).toNat,?_⟩
  intro z hz
  rw [Multiset.mem_singleton.mp hz,map_add,map_nsmul,nsmul_eq_mul,Int.toNat_of_nonneg (by omega),add_mul,one_mul,mul_comm t]
  have := Int.emod_add_mul_ediv (L-w β-1) (w g)
  have := Int.emod_nonneg (L-w β-1) pos.ne'
  have := Int.emod_lt_of_pos (L-w β-1) pos
  unfold t
  omega

theorem below_branch (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hg : g ∈ S) (le : w g ≤ D) (small : w β < L+D)
    (single : ∀ n : ℕ, test {β+n • g}) (q : ℕ) (r : ℤ) :
    ∃ c ∈ (windows finite L D 1).erase 0, 0 < delta D 0
        (cutCount w S L 1 β test (q • g) c) r := by
  obtain ⟨j,inside⟩ := push_window (pos g hg) le small
  have mem : ({β+j • g} : Multiset G) ∈ (windows finite L D 1).erase 0 :=
    mem_erase.mpr ⟨by simp,(mem_windows finite hl).mpr ⟨inside,by simp⟩⟩
  refine ⟨_,mem,?_⟩
  rw [delta_zero,cutCount,Multiset.card_singleton,Nat.sub_self,zero_smul,Multiset.sum_singleton,
    sub_zero]
  apply count_pos finite pos hl
  refine ⟨(Multiset.replicate j g,0),?_,fun _ h =>
    (Multiset.notMem_zero _ h).elim,rfl,by simpa only [add_zero] using single j,?_⟩
  · intro z hz
    exact (Multiset.mem_replicate.mp hz).2.symm ▸ hg
  change β-(β+j • g)+(Multiset.replicate j g).sum = (0 : Multiset G).sum
  rw [Multiset.sum_replicate,Multiset.sum_zero]
  abel

theorem one_lower (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hg : g ∈ S) (positive : 0 < D) (top : L-1 ≤ r) (per : Periodic w S L D test)
    (budget : Budget w S β r) (single : ∀ y, π y = π β → test {y}) (last : S = {g})
    (zero : π g = 0) : 0 < delta D 1 (count w S L 1 β test) r := by
  obtain ⟨q,step,ok⟩ := per g hg
  have live : 0 < q := by
    by_contra! small
    rw [show q = 0 by omega,zero_smul,map_zero] at step
    omega
  have cost : w g ≤ D := by
    rw [← step,map_nsmul,nsmul_eq_mul]
    exact le_mul_of_one_le_left (pos g hg).le (by omega)
  have bound : w β - w g ≤ r := by simpa only [Budget,last,sum_singleton] using budget
  apply delta_strict finite pos hl positive.le top per budget hg step ok (i := 0)
  by_cases fit : L ≤ w β - w g
  · left
    refine ⟨q-1,by omega,?_⟩
    have bal : β-1 • (q • g)+(q-1) • g = β-g := by
      rw [one_smul,show q • g = (q-1) • g+g from by rw [← succ_nsmul,Nat.sub_add_cancel live]]
      abel
    rw [delta_zero,bal]
    apply count_pos finite (fun z hz => pos z (mem_erase.mp hz).2) hl
    refine ⟨(0,{β-g}),fun _ h => (Multiset.notMem_zero _ h).elim,?_,by simp,
      single _ (by rw [map_sub,zero,sub_zero]),by simp⟩
    intro z hz
    rw [Multiset.mem_singleton.mp hz,map_sub]
    exact ⟨fit,bound⟩
  right
  exact below_branch finite pos hl hg cost (by omega) (fun n =>
    single _ (by rw [map_add,map_nsmul,zero,smul_zero,add_zero])) q r

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {V : Finset G} {q : ℕ} {test : Multiset G → Prop}

theorem projected_one (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (live : S.Nonempty) (positive : 0 < D) (top : L-1 ≤ r) (per : Periodic w S L D test)
    (budget : Budget w S β r) (single : ∀ y, π y = π β → test {y})
    (zero : ∀ z ∈ S, π z = 0) :
    0 < delta D S.card (count w S L 1 β test) r := by
  induction S using Finset.strongInductionOn generalizing β with
  | _ S ih =>
    obtain ⟨g,hg⟩ := live
    by_cases last : S = {g}
    · rw [show S.card = 1 by rw [last,card_singleton]]
      exact one_lower finite pos hl hg positive top per budget single last (zero g hg)
    obtain ⟨z,hz,out⟩ := not_subset.mp (show ¬ S ⊆ {g} from
      fun sub => last (Subset.antisymm sub (singleton_subset_iff.mpr hg)))
    have ne : g ≠ z := fun e => out (mem_singleton.mpr e.symm)
    obtain ⟨q,step,ok⟩ := per z hz
    have live : 0 < q := by
      by_contra! small
      rw [show q = 0 by omega,zero_smul,map_zero] at step
      omega
    rw [← card_erase_add_one hz]
    apply delta_strict finite pos hl positive.le top per budget hz step ok
    left
    refine ⟨q-1,by omega,?_⟩
    have bal : β-1 • (q • z)+(q-1) • z = β-z := by
      rw [one_smul,show q • z = (q-1) • z+z from by rw [← succ_nsmul,Nat.sub_add_cancel live]]
      abel
    rw [bal]
    have eq : w (β-z) - ∑ t ∈ S.erase z, w t = w β - ∑ t ∈ S, w t := by
      rw [map_sub,← add_sum_erase _ _ hz]
      abel
    exact ih _ (erase_ssubset hz) (fun t ht => pos t (mem_erase.mp ht).2)
      ⟨g,mem_erase.mpr ⟨ne,hg⟩⟩ (fun t ht => per t (mem_erase.mp ht).2)
      (by rw [Budget,eq]; exact budget)
      (fun y e => single y (by rwa [map_sub,zero z hz,sub_zero] at e))
      (fun t ht => zero t (mem_erase.mp ht).2)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {V : Finset G} {q : ℕ} {test : Multiset G → Prop}

theorem projected_many (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (live : S.Nonempty) (positive : 0 < D) (top : L-1 ≤ r) (per : Periodic w S L D test)
    (budget : Budget w S β r) {m : Multiset (Residues S)} {i : ℕ}
    (size : m.card = i+1) (sum : residue S β = m.sum)
    (pass : ∀ b, b.map (residue S) = m → test b) :
    0 < delta D (S.card+i) (count w S L (i+1) β test) r := by
  induction i generalizing m test β with
  | zero =>
    obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp size
    rw [Multiset.sum_singleton] at sum
    rw [Nat.add_zero]
    apply projected_one (π := residue S) finite pos hl live positive top per budget _
      (fun _ h => residue_zero h)
    intro y eq
    apply pass
    rw [Multiset.map_singleton,eq,sum]
  | succ i ih =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < m.card))
    obtain ⟨b,eq⟩ := Multiset.exists_cons_of_mem hz
    rw [eq,Multiset.card_cons] at size
    rw [eq,Multiset.sum_cons] at sum
    obtain ⟨g,hg⟩ := live
    obtain ⟨q,step,ok⟩ := per g hg
    have div : Stride w S D := fun t ht => by
      obtain ⟨j,val,_⟩ := per t ht
      exact ⟨j,val⟩
    obtain ⟨y,proj,inside⟩ := residue_window hg (pos g hg) (div.lo positive hg (pos g hg)) L z
    have mem : ({y} : Multiset G) ∈ (windows finite L D (i+1+1)).erase 0 :=
      mem_erase.mpr ⟨by simp,(mem_windows finite hl).mpr ⟨inside,by simp⟩⟩
    rw [← Nat.add_assoc]
    apply delta_strict finite pos hl positive.le top per budget hg step ok
    right
    refine ⟨_,mem,?_⟩
    have bound := budget.cut (step.symm ▸ positive.le) hl inside.above (i+1+1)
    unfold cutCount
    rw [Multiset.card_singleton,Nat.add_sub_cancel,Multiset.sum_singleton] at bound ⊢
    refine ih (per.fix inside.above) bound (m := b) (by omega) ?_ ?_
    · rw [map_sub,map_sub,sum,proj,map_nsmul,map_nsmul,residue_zero hg,smul_zero,
        smul_zero,sub_zero,add_sub_cancel_left]
    intro u eu
    apply pass
    rw [Multiset.map_add,Multiset.map_singleton,proj,eu,Multiset.singleton_add,eq]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

theorem packet (hit : Attained Q k) :
    ∃ m : Multiset Q, m.card = k ∧ m.sum = 0 ∧
      ∀ u ≤ m, u.sum = 0 → u = 0 ∨ u = m := by
  obtain ⟨I,A,f,atom,len⟩ := hit
  refine ⟨entries f A,(entries_size ..).trans len,atom.zero,?_⟩
  intro u sub zero
  obtain ⟨T,ta,rfl⟩ := entries_part sub
  rcases T.eq_empty_or_nonempty with null|live
  · exact Or.inl (entries_zero.mpr null)
  exact Or.inr (congrArg (entries f) (atom.least T ta live zero))

theorem packet_pass (supp : Supported S a)
    {m : Multiset (Residues S)} (least : ∀ u ≤ m, u.sum = 0 → u = 0 ∨ u = m)
    (b : Multiset G) (eq : b.map (residue S) = m) : Guard (Extend S a) b := by
  intro u v ev one _
  have sum : (u.map (residue S)).sum = 0 := by
    rw [← AddMonoidHom.map_multiset_sum]
    exact one.zero supp
  rw [ev,Multiset.map_add] at eq
  have le : u.map (residue S) ≤ m := by rw [← eq]; exact Multiset.le_add_right ..
  rcases least _ le sum with zero|full
  · exact Or.inl (Multiset.map_eq_zero.mp zero)
  right
  rw [← full] at eq
  exact Multiset.map_eq_zero.mp (add_left_cancel (eq.trans (add_zero _).symm))

def primary (S : Finset G) (C k : ℕ) : Frame G := (C • S.val,0,k)

omit [AddCommGroup G] in
theorem primary_sub (S : Finset G) (C k : ℕ) : Supported S (primary S C k).1 := by
  intro z hz
  have h : 0 < (C • S.val).count z := Multiset.count_pos.mpr hz
  rw [Multiset.count_nsmul] at h
  exact Multiset.count_pos.mp (Nat.pos_of_mul_pos_left h)

omit [AddCommGroup G] in
theorem primary_active (sub : S ⊆ U) (hc : 0 < C) (k : ℕ) :
    active U C (primary S C k).1 = S := by
  ext z
  rw [active_mem]
  constructor
  · rintro ⟨_,many⟩
    exact primary_sub S C k z (Multiset.count_pos.mp (hc.trans_le many))
  intro hz
  exact ⟨sub hz,(active_mem.mp (show z ∈ active S C (filled S C).1 by
    rw [filled_active]; exact hz)).2⟩

theorem primary_valid (ok : ∀ z ∈ U, 1 ≤ w z ∧ w z ≤ p)
    (sub : S ⊆ U) (_hc : 0 < C) (hk : 0 < k) (L : ℤ) :
    Valid w U C p L (primary S C k) := by
  have supp : Supported U (primary S C k).1 := fun z hz => sub (primary_sub S C k z hz)
  refine ⟨⟨supp.inside ok,fun z hz => ok z (active_mem.mp hz).1,
    fun _ hz => (active_mem.mp hz).2⟩,supp,?_,fun _ h => (Multiset.notMem_zero _ h).elim,?_⟩
  · change C • S.val ≤ C • U.val
    exact nsmul_le_nsmul_right (val_le_iff.mpr sub) C
  change 0 < (0 : Multiset G).card+k
  simpa using hk

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

variable {V : Finset (ℤ × H)} {i : ℕ}

theorem Level.primary_delta [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (sub : V ⊆ U) (live : V.Nonempty) (len : Attained (Residues V) (i+1)) :
    0 < delta D (V.card+i)
      (volume (step H) U C p ((C:ℤ)*p) (primary V C (i+1))) r := by
  let j := primary V C (i+1)
  have v : Valid (step H) U C p ((C:ℤ)*p) j := primary_valid ok sub lev.hc (Nat.succ_pos i) _
  have same : active U C j.1 = V := primary_active sub lev.hc _
  have non : (active U C j.1).Nonempty := same.symm ▸ live
  have seed := v.seed
  have budget := v.budget ok lo
  rw [lev.delta_volume v non pos.le lo]
  rw [same] at seed budget ⊢
  obtain ⟨m,size,zero,least⟩ := packet len
  have supp : Supported V j.1 := primary_sub _ _ _
  refine projected_many step_windows (fun z hz => (ok z (sub hz)).1) lev.positive live
    pos (max_le_iff.mp lo).1 (lev.stride seed v.low.above (div.restrict sub) pos.le)
    budget size ?_ ?_
  · rw [offset,show j.2.1 = 0 by rfl,Multiset.sum_zero,sub_zero,supp.vanish,zero]
  intro b hb
  change Guard (Extend V j.1) (0+b)
  rw [zero_add]
  exact packet_pass supp least b hb

theorem appears {i : ℕ} {U : Finset G} {j : Frame G} (pos : 0 ≤ D) (yes : 0 < delta D i (volume w U C p L j) r) :
    j ∈ frames w U C p L := by
  by_contra missing
  have zero : volume w U C p L j = fun _ => 0 := by
    funext t
    have eq : piece w U C p L j t = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => missing ⟨t,x,hx⟩
    rw [volume,eq,Set.ncard_empty,Nat.cast_zero]
  rw [zero,(zero_vanish pos r i).delta_eq le_rfl] at yes
  omega

theorem Level.rank_delta [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (live : U.Nonempty)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r) :
    0 < delta D (rank U) (total (step H) U p) r := by
  obtain ⟨V,sub,non,eq⟩ := best live
  obtain ⟨g,hg⟩ := non
  have _ := finite_residues hg (show 0 < g.1 from (ok g (sub hg)).1)
  have len := davenport_attained (Residues V)
  have ne := davenport_pos (Residues V)
  let i := davenport (Residues V)-1
  have prec : davenport (Residues V) = i+1 := by unfold i; omega
  rw [prec] at len
  have yes := lev.primary_delta ok pos div lo sub ⟨_,hg⟩ len
  rw [score,prec,show V.card+(i+1)-1 = V.card+i by omega] at eq
  rw [eq,lev.delta_total _ _ pos.le]
  exact sum_pos' (fun _ hj => (lev.piece_rank ok pos.le div lo
    ((Set.Finite.mem_toFinset _).mp hj)).2 _) ⟨_,(Set.Finite.mem_toFinset _).mpr
      (appears pos.le yes),yes⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

def threshold (U : Finset G) (w : G →+ ℤ) (p : ℤ) (d : ℕ) :=
  startAt w U (copies p d) ((copies p d:ℤ)*p)

theorem exact_rank [Fintype H] (hp : 0 < p) (cap : Cap H d)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (live : U.Nonempty)
    (lo : threshold U (step H) p d ≤ r) :
    let D : ℤ := stride (step H) U
    let N := total (step H) U p
    (∀ i, 0 ≤ delta D i N r) ∧ 0 < delta D (rank U) N r ∧
      delta D (rank U+1) N r = 0 := by
  have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
  have big := Int.natCast_pos.mpr (stride_pos pos)
  have div := stride_ok pos
  have lev := make_level hp cap
  refine ⟨?_,lev.rank_delta ok live big div lo,(lev.rank_law ok big.le div lo).delta_eq le_rfl⟩
  intro i
  rw [lev.delta_total _ _ big.le]
  exact sum_nonneg fun _ hj => (lev.piece_rank ok big.le div lo
    ((Set.Finite.mem_toFinset _).mp hj)).2 i

theorem rank_newton [Fintype H] (hp : 0 < p) (cap : Cap H d)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (lo : threshold U (step H) p d ≤ r) (t : ℕ) :
    let D : ℤ := stride (step H) U
    let N := total (step H) U p
    N (r+t*D) = ∑ i ∈ range (rank U+1), (t.choose i:ℤ) * delta D i N r := by
  have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
  have non := Int.natCast_nonneg (stride (step H) U)
  exact ((make_level hp cap).rank_law ok non (stride_ok pos) lo).newton non le_rfl t

end

end QuotaMoves.Census
end
