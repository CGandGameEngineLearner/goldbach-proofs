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

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι G : Type*} [AddCommGroup G] {s t : Finset ι}
variable {p : ι → G} {g : ι → ℤ} {i : ι}

structure Atom (p : ι → G) (s : Finset ι) : Prop where
  nonempty : s.Nonempty
  zero : ∑ i ∈ s, p i = 0
  least : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, p i) = 0 → t = s

theorem smaller (h : t ⊆ s) (e : t.Nonempty) : (s \ t).card < s.card := by
  rw [card_sdiff_of_subset h]
  have a := card_le_card h
  have b := card_pos.mpr e
  omega

theorem remove_zero (h : t ⊆ s) (a : ∑ i ∈ s, p i = 0) (b : ∑ i ∈ t, p i = 0) :
    ∑ i ∈ s \ t, p i = 0 := by
  simpa only [a,b,add_zero] using (sum_sdiff (f := p) h)

theorem marked (z : ∑ j ∈ s, p j = 0) (hi : i ∈ s) :
    ∃ t ⊆ s, i ∈ t ∧ Atom p t := by
  let F := s.powerset.filter fun u => i ∈ u ∧ (∑ j ∈ u, p j) = 0
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ i ∈ u ∧ (∑ j ∈ u, p j) = 0 := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,hi,z⟩⟩
  obtain ⟨h,atI,zu⟩ := (mem u).mp hu
  refine ⟨u,h,atI,⟨i,atI⟩,zu,?_⟩
  intro v hv ne zv
  by_cases inside : i ∈ v
  · exact eq_of_subset_of_card_le hv (small _ ((mem v).mpr ⟨hv.trans h,inside,zv⟩))
  · have hs := small _ ((mem (u \ v)).mpr
      ⟨sdiff_subset.trans h,mem_sdiff.mpr ⟨atI,inside⟩,remove_zero hv zu zv⟩)
    exact ((smaller hv ne).not_ge hs).elim

theorem profitable (z : ∑ j ∈ s, p j = 0) (pos : 0 < ∑ j ∈ s, g j) :
    ∃ t ⊆ s, Atom p t ∧ 0 < ∑ j ∈ t, g j := by
  let F := s.powerset.filter fun u => (∑ j ∈ u, p j) = 0 ∧ 0 < ∑ j ∈ u, g j
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ (∑ j ∈ u, p j) = 0 ∧ 0 < ∑ j ∈ u, g j := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,z,pos⟩⟩
  obtain ⟨h,zu,hg⟩ := (mem u).mp hu
  have ne : u.Nonempty := by
    rcases u.eq_empty_or_nonempty with e|e
    · simp [e] at hg
    · exact e
  refine ⟨u,h,⟨ne,zu,?_⟩,hg⟩
  intro v hv nv zv
  by_cases good : 0 < ∑ j ∈ v, g j
  · exact eq_of_subset_of_card_le hv (small _ ((mem v).mpr ⟨hv.trans h,zv,good⟩))
  · have add := sum_sdiff (f := g) hv
    have hs := small _ ((mem (u \ v)).mpr
      ⟨sdiff_subset.trans h,remove_zero hv zu zv,by omega⟩)
    exact ((smaller hv nv).not_ge hs).elim

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {s : Finset ι} {p : ι → G} {q : ι → H} {B D : Finset (Finset ι)}

theorem sum_pairs (s : Finset ι) (p : ι → G) (q : ι → H) :
    (∑ i ∈ s, (p i,q i)) = (∑ i ∈ s, p i, ∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rfl
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,sum_insert hi,ih,Prod.mk_add_mk]

theorem pair_zero (s : Finset ι) (p : ι → G) (q : ι → H) :
    ((∑ i ∈ s, (p i,q i)) = 0 ↔ (∑ i ∈ s, p i) = 0 ∧ (∑ i ∈ s, q i) = 0) := by
  rw [sum_pairs,Prod.ext_iff]
  rfl

structure Packets (p : ι → G) (s : Finset ι) (B : Finset (Finset ι)) : Prop where
  cover : B.biUnion id = s
  separate : (B : Set (Finset ι)).PairwiseDisjoint id
  small : ∀ t ∈ B, Atom p t

theorem Packets.sub (b : Packets p s B) {t : Finset ι} (h : t ∈ B) : t ⊆ s := by
  rw [← b.cover]
  exact subset_biUnion_of_mem id h

theorem packets (z : ∑ i ∈ s, p i = 0) : ∃ B, Packets p s B := by
  induction e : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · subst s
      exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨t,sub,_,a⟩ := marked z hi
    obtain ⟨B,b⟩ := ih _ ((smaller sub a.nonempty).trans_eq e) (remove_zero sub z a.zero) rfl
    refine ⟨insert t B,?_,?_,?_⟩
    · rw [biUnion_insert,b.cover,id_eq,union_comm,sdiff_union_of_subset sub]
    · intro u hu v hv d
      rcases mem_insert.mp hu with rfl|x <;> rcases mem_insert.mp hv with rfl|y
      · exact (d rfl).elim
      · exact disjoint_of_subset_right (b.sub y) disjoint_sdiff
      · exact disjoint_of_subset_left (b.sub x) sdiff_disjoint
      · exact b.separate x y d
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact a
      · exact b.small u h

theorem Packets.sum (b : Packets p s B) (q : ι → H) :
    (∑ t ∈ B, ∑ i ∈ t, q i) = ∑ i ∈ s, q i := by
  rw [← b.cover]
  exact (sum_biUnion (f := q) b.separate).symm

theorem Packets.labels (b : Packets p s B) (a : Atom (fun i => (p i,q i)) s) :
    Atom (fun t : Finset ι => ∑ i ∈ t, q i) B := by
  obtain ⟨i,hi⟩ := a.nonempty
  rw [← b.cover] at hi
  obtain ⟨u,hu,_⟩ := mem_biUnion.mp hi
  refine ⟨⟨u,hu⟩,?_,?_⟩
  · rw [b.sum]
    exact ((pair_zero s p q).mp a.zero).2
  intro D sub ne z
  have sep : (D : Set (Finset ι)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr sub) b.separate
  have small : D.biUnion id ⊆ s := biUnion_subset.mpr fun t ht => b.sub (sub ht)
  obtain ⟨t,ht⟩ := ne
  have hit := (b.small t (sub ht)).nonempty
  have full : D.biUnion id = s := by
    apply a.least _ small (hit.mono (subset_biUnion_of_mem id ht))
    apply (pair_zero _ _ _).mpr
    rw [sum_biUnion sep,sum_biUnion sep]
    exact ⟨sum_eq_zero fun w hw => (b.small w (sub hw)).zero,z⟩
  apply Subset.antisymm sub
  intro w hw
  obtain ⟨j,hj⟩ := (b.small w hw).nonempty
  have mem : j ∈ D.biUnion id := full.symm ▸ b.sub hw hj
  obtain ⟨v,hv,jv⟩ := mem_biUnion.mp mem
  have same : w = v := by
    by_contra d
    exact disjoint_left.mp (b.separate hw (sub hv) d) hj jv
  exact same.symm ▸ hv

theorem Atom.multiply {g : ι → ℤ} {r : ℕ} {w : ℤ}
    (a : Atom (fun i => (p i,q i)) s)
    (labels : ∀ (B : Finset (Finset ι)) (f : Finset ι → H), Atom f B → B.card ≤ r)
    (pos : 0 ≤ w) (bound : ∀ t ⊆ s, Atom p t → (∑ i ∈ t, g i) ≤ w) :
    (∑ i ∈ s, g i) ≤ (r : ℤ)*w := by
  obtain ⟨B,b⟩ := packets ((pair_zero s p q).mp a.zero).1
  have limit := labels _ _ (b.labels a)
  calc
    _ = ∑ t ∈ B, ∑ i ∈ t, g i := (b.sum g).symm
    _ ≤ ∑ _t ∈ B, w := sum_le_sum fun t ht => bound t (b.sub ht) (b.small t ht)
    _ = (B.card : ℤ)*w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) pos

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s : Finset ι} {q : ι → H}

theorem distinct_sums (h : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, q i) ≠ 0) :
    ∃ R : Finset H, R.card = s.card+1 ∧ ∀ x ∈ R, ∃ t ⊆ s, (∑ i ∈ t, q i) = x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨{0},by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R,count,realized⟩ := ih fun t ht => h t (ht.trans (subset_insert i s))
    let z := ∑ j ∈ insert i s, q j
    have fresh : z ∉ R := by
      intro mem
      obtain ⟨t,sub,x⟩ := realized z mem
      have non : (insert i s \ t).Nonempty :=
        ⟨i,mem_sdiff.mpr ⟨mem_insert_self _ _,fun w => hi (sub w)⟩⟩
      have diff := sum_sdiff (f := q) (sub.trans (subset_insert i s))
      rw [x] at diff
      exact h _ sdiff_subset non (add_right_cancel (diff.trans (zero_add z).symm))
    refine ⟨insert z R,by rw [card_insert_of_notMem fresh,count,card_insert_of_notMem hi],?_⟩
    intro x hx
    rcases mem_insert.mp hx with e|mem
    · exact ⟨_,Subset.rfl,e.symm⟩
    obtain ⟨t,sub,w⟩ := realized x mem
    exact ⟨t,sub.trans (subset_insert _ _),w⟩

theorem Atom.finite [Fintype H] (a : Atom q s) : s.card ≤ Fintype.card H := by
  obtain ⟨i,hi⟩ := a.nonempty
  have no : ∀ t ⊆ s.erase i, t.Nonempty → (∑ j ∈ t, q j) ≠ 0 := by
    intro t sub ne z
    have full := a.least t (sub.trans (erase_subset _ _)) ne z
    exact notMem_erase i s (sub (full.symm ▸ hi))
  obtain ⟨R,count,_⟩ := distinct_sums no
  rw [card_erase_add_one hi] at count
  exact count ▸ card_le_univ R

def Cap (H : Type) [AddCommGroup H] (d : ℕ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (q : ι → H), Atom q s → s.card ≤ d

def Attained (H : Type) [AddCommGroup H] (d : ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (q : ι → H), Atom q s ∧ s.card = d

theorem cardinal_cap (H : Type) [AddCommGroup H] [Fintype H] : Cap H (Fintype.card H) :=
  fun _ _ _ a => a.finite

theorem cyclic_cap (d : ℕ) [NeZero d] : Cap (ZMod d) d := by
  have h := cardinal_cap (ZMod d)
  rwa [ZMod.card] at h

theorem cyclic_attained (d : ℕ) [NeZero d] : Attained (ZMod d) d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨ℕ,range d,fun _ => 1,⟨⟨0,mem_range.mpr hd⟩,?_,?_⟩,card_range d⟩
  · rw [sum_const,card_range,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff]
  · intro t sub ne z
    rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at z
    apply eq_of_subset_of_card_le sub
    rw [card_range]
    exact Nat.le_of_dvd (card_pos.mpr ne) z

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {s t : Finset ι} {p : ι → G} {q : ι → H} {g : ι → ℤ} {d : ℕ} {W : ℤ}

theorem packets_with (z : ∑ i ∈ s, p i = 0) (sub : t ⊆ s) (small : Atom p t) :
    ∃ B, Packets p s B ∧ t ∈ B := by
  obtain ⟨B,b⟩ := packets (remove_zero sub z small.zero)
  refine ⟨insert t B,⟨?_,?_,?_⟩,mem_insert_self ..⟩
  · rw [biUnion_insert,b.cover,id_eq,union_comm,sdiff_union_of_subset sub]
  · intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|x <;> rcases mem_insert.mp hv with rfl|y
    · exact (ne rfl).elim
    · exact disjoint_of_subset_right (b.sub y) disjoint_sdiff
    · exact disjoint_of_subset_left (b.sub x) sdiff_disjoint
    · exact b.separate x y ne
  · intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact small
    · exact b.small u h

structure TagBound (p : ι → G) (q : ι → H) (g : ι → ℤ) (s : Finset ι)
    (d : ℕ) (W : ℤ) : Prop where
  atom : Atom (fun i => (p i,q i)) s
  cap : ∀ (B : Finset (Finset ι)) (h : Finset ι → H), Atom h B → B.card ≤ d
  pos : 0 < W
  bound : ∀ t ⊆ s, Atom p t → (∑ i ∈ t, g i) ≤ W

namespace TagBound

variable (h : TagBound p q g s d W)
include h

theorem total : (∑ i ∈ s, g i) ≤ (d:ℤ)*W :=
  h.atom.multiply h.cap h.pos.le h.bound

theorem cost {B : Finset (Finset ι)} (b : Packets p s B) :
    (∑ i ∈ s, g i) ≤ (B.card:ℤ)*W ∧ B.card ≤ d := by
  refine ⟨?_,h.cap _ _ (b.labels h.atom)⟩
  rw [← b.sum g,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun u hu => h.bound u (b.sub hu) (b.small _ hu)

theorem loss (sub : t ⊆ s) (a : Atom p t) :
    W-(∑ i ∈ t, g i) ≤ (d:ℤ)*W-(∑ i ∈ s, g i) := by
  obtain ⟨B,b,mem⟩ := packets_with ((pair_zero s p q).mp h.atom.zero).1 sub a
  have bound : (∑ u ∈ B.erase t, ∑ i ∈ u, g i) ≤ ((B.erase t).card:ℤ)*W := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun u hu => h.bound u (b.sub (mem_of_mem_erase hu))
      (b.small u (mem_of_mem_erase hu))
  have card := card_erase_add_one mem
  have cap := (h.cost b).2
  have c := mul_le_mul_of_nonneg_right
    (show ((B.erase t).card:ℤ)+1 ≤ d by omega) h.pos.le
  have z := sum_erase_add B (fun u => ∑ i ∈ u, g i) mem
  rw [b.sum g] at z
  linarith only [c,z,bound]

theorem loss_of_nonnegative (nn : ∀ i ∈ s, 0 ≤ g i) (sub : t ⊆ s) (nt : t.Nonempty)
    (zero : ∑ i ∈ t, p i = 0) :
    W-(∑ i ∈ t, g i) ≤ (d:ℤ)*W-(∑ i ∈ s, g i) := by
  obtain ⟨i,hi⟩ := nt
  obtain ⟨u,ut,_,small⟩ := marked zero hi
  have z := sum_le_sum_of_subset_of_nonneg (f := g) ut (fun j hj _ => nn j (sub hj))
  exact (sub_le_sub_left z W).trans (h.loss (ut.trans sub) small)

theorem tight (full : (d:ℤ)*W ≤ ∑ i ∈ s, g i) (sub : t ⊆ s) (a : Atom p t) :
    ∑ i ∈ t, g i = W := by
  have := h.loss sub a
  exact le_antisymm (h.bound t sub a) (by omega)

theorem pieces (full : (d:ℤ)*W ≤ ∑ i ∈ s, g i) {B : Finset (Finset ι)}
    (b : Packets p s B) : B.card = d := by
  obtain ⟨l,k⟩ := h.cost b
  have := le_of_mul_le_mul_right (full.trans l) h.pos
  omega

end TagBound

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace PacketSum

open AddMonoidAlgebra

variable {H ι : Type*} [AddCommGroup H] {K : Type*} [CommRing K]
variable {u : ι → H} {s t : Finset ι} {i j : ι} {x y : H} {d : ℕ}

def diff (K : Type*) [CommRing K] (x : H) : AddMonoidAlgebra K H :=
  1 - single x 1

def table (K : Type*) [CommRing K] (u : ι → H) (s : Finset ι) :=
  ∏ i ∈ s, diff K (u i)

def Avoids (u : ι → H) (s : Finset ι) :=
  ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, u i) ≠ 0

def Ceiling (K ι H : Type*) [CommRing K] [AddCommGroup H] (d : ℕ) : Prop :=
  ∀ (u : ι → H) (s : Finset ι), d ≤ s.card+1 → ∀ x : H, diff K x * table K u s = 0

theorem coeff_diff (x y : H) (v : AddMonoidAlgebra K H) :
    (diff K x * v).coeff y = v.coeff y - v.coeff (-x+y) := by
  rw [diff,sub_mul,one_mul,coeff_sub,Finsupp.sub_apply,coeff_single_mul_apply,one_mul]

theorem insert_table (hi : i ∉ s) :
    table K u (insert i s) = diff K (u i) * table K u s := by
  exact prod_insert hi

theorem empty_coeff (x : H) :
    (table K u ∅).coeff x = if (0:H) = x then 1 else 0 := by
  rw [table,prod_empty,one_def,coeff_single,Finsupp.single_apply]

theorem trace_nonzero (h : (table K u s).coeff x ≠ 0) :
    ∃ t ⊆ s, ∑ i ∈ t, u i = x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [empty_coeff] at h
    refine ⟨∅,Subset.rfl,?_⟩
    rw [sum_empty]
    by_contra z
    exact h (ite_eq_right z)
  | @insert i s hi ih =>
    rw [insert_table hi,coeff_diff] at h
    by_cases z : (table K u s).coeff x = 0
    · have non : (table K u s).coeff (-u i+x) ≠ 0 := by
        intro e
        exact h (by rw [z,e,sub_zero])
      obtain ⟨t,ts,v⟩ := ih non
      exact ⟨insert i t,insert_subset_insert i ts,by
        rw [sum_insert (fun m => hi (ts m)),v,add_neg_cancel_left]⟩
    obtain ⟨t,ts,v⟩ := ih z
    exact ⟨t,ts.trans (subset_insert _ _),v⟩

theorem Avoids.at_zero (h : Avoids u s) : (table K u s).coeff 0 = 1 := by
  induction s using Finset.induction_on with
  | empty => rw [empty_coeff,ite_eq_left rfl]
  | @insert i s hi ih =>
    have f : Avoids u s := fun t h' => h t (h'.trans (subset_insert _ _))
    rw [insert_table hi,coeff_diff,ih f,add_zero]
    have z : (table K u s).coeff (-u i) = 0 := by
      by_contra bad
      obtain ⟨t,ts,v⟩ := trace_nonzero bad
      exact h _ (insert_subset_insert i ts) (insert_nonempty _ _)
        (by rw [sum_insert (fun m => hi (ts m)),v,add_neg_cancel])
    rw [z,sub_zero]

theorem Ceiling.constant (b : Ceiling K ι H d) (h : Avoids u s)
    (size : d ≤ s.card+1) (x : H) : (table K u s).coeff x = 1 := by
  have e := congrArg (fun v : AddMonoidAlgebra K H => v.coeff x) (b u s size x)
  change (diff K x * table K u s).coeff x = (0 : AddMonoidAlgebra K H).coeff x at e
  rw [coeff_diff,neg_add_cancel,h.at_zero,coeff_zero,Finsupp.zero_apply] at e
  exact sub_eq_zero.mp e

theorem Ceiling.short [Nontrivial K] (b : Ceiling K ι H d) (hd : 0 < d)
    (h : Avoids u s) : s.card < d := by
  by_contra! le
  obtain ⟨i,hi⟩ := card_pos.mp (hd.trans_le le)
  have z := b u (s.erase i) (by have := card_erase_add_one hi; omega) (u i)
  rw [← insert_table (notMem_erase i s),insert_erase hi] at z
  have v := h.at_zero (K := K)
  rw [z,coeff_zero,Finsupp.zero_apply] at v
  exact zero_ne_one v

theorem Ceiling.bound [Nontrivial K] (b : Ceiling K ι H d) (hd : 0 < d)
    (a : Atom u s) : s.card ≤ d := by
  obtain ⟨i,hi⟩ := a.nonempty
  have h : Avoids u (s.erase i) := by
    intro t ts live zero
    have full := a.least _ (ts.trans (erase_subset _ _)) live zero
    exact notMem_erase i s (ts (full.symm ▸ hi))
  have := b.short hd h
  have := card_erase_add_one hi
  omega

end PacketSum

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace PacketSum

variable {I J K : Type*} [Fintype I] [Fintype J] [CommRing K]

theorem overloaded {q : J → ℕ} (large : (∑ j, (q j-1)) < Fintype.card I) (v : I → J) :
    ∃ j, q j ≤ (univ.filter fun i => v i = j).card := by
  by_contra! h
  have eq := card_eq_sum_card_fiberwise (s := (univ : Finset I)) (t := univ) (f := v)
    (fun _ _ => mem_univ _)
  rw [card_univ] at eq
  apply large.not_ge
  rw [eq]
  exact sum_le_sum fun j _ => by have := h j; omega

theorem basis_product {q : J → ℕ} (b : J → K) (nil : ∀ j, b j ^ q j = 0)
    (large : (∑ j, (q j-1)) < Fintype.card I) (v : I → J) : (∏ i, b (v i)) = 0 := by
  obtain ⟨j,hj⟩ := overloaded large v
  rw [← prod_fiberwise univ v (fun i => b (v i))]
  apply prod_eq_zero (mem_univ j)
  have e (i : I) (hi : i ∈ univ.filter fun k => v k = j) : b (v i) = b j := by
    rw [(mem_filter.mp hi).2]
  rw [prod_congr rfl e,prod_const]
  exact pow_eq_zero_of_le hj (nil j)

theorem expanded {q : J → ℕ} (b : J → K) (nil : ∀ j, b j ^ q j = 0)
    (large : (∑ j, (q j-1)) < Fintype.card I) (z : I → K)
    (split : ∀ i, ∃ c : J → K, z i = ∑ j, c j * b j) :
    (∏ i, z i) = 0 := by
  choose c e using split
  rw [prod_congr rfl (fun i (_ : i ∈ (univ : Finset I)) => e i),
    Fintype.prod_sum (κ := fun _ : I => J) (fun i j => c i j * b j)]
  refine sum_eq_zero fun v _ => ?_
  rw [prod_mul_distrib,basis_product b nil large v,mul_zero]

theorem longer {q : J → ℕ} (b : J → K) (nil : ∀ j, b j ^ q j = 0)
    {ι : Type*} {s : Finset ι} (large : (∑ j, (q j-1)) < s.card+1)
    (x : K) (z : ι → K) (one : ∃ c : J → K, x = ∑ j, c j * b j)
    (split : ∀ i, ∃ c : J → K, z i = ∑ j, c j * b j) :
    x * (∏ i ∈ s, z i) = 0 := by
  let f : Option s → K := fun i => Option.elim i x (fun a => z a)
  have e : (∑ j, (q j-1)) < Fintype.card (Option s) := by
    rwa [Fintype.card_option,Fintype.card_coe]
  have h := expanded b nil e f (by
    intro i
    cases i with
    | none => exact one
    | some i => exact split i)
  rw [Fintype.prod_option,univ_eq_attach] at h
  change x * (∏ a ∈ s.attach, z a.val) = 0 at h
  rwa [prod_attach] at h

end PacketSum

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace PacketSum

open AddMonoidAlgebra

variable {J H K : Type*} [Fintype J] [AddCommGroup H] [CommRing K] {v : J → H} {x y : H}

def Built (K : Type*) [CommRing K] (v : J → H) (x : H) : Prop :=
  ∃ c : J → AddMonoidAlgebra K H, diff K x = ∑ j, c j * diff K (v j)

theorem Built.nil : Built K v 0 := by
  refine ⟨fun _ => 0,?_⟩
  simp only [diff,zero_mul,sum_const_zero,one_def,sub_self]

theorem Built.basis (j : J) : Built K v (v j) := by
  refine ⟨fun i => if j = i then 1 else 0,?_⟩
  simp only [ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

theorem Built.add (a : Built K v x) (b : Built K v y) : Built K v (x+y) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨e,k⟩ := b
  refine ⟨fun i => c i + single x 1 * e i,?_⟩
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,← h,← k]
  rw [diff,diff,diff,mul_sub,mul_one,single_mul_single,one_mul]
  abel

theorem Built.multiple (m : ℕ) (j : J) : Built K v (m • v j) := by
  induction m with
  | zero => rw [zero_smul]; exact Built.nil
  | succ m ih => rw [succ_nsmul]; exact ih.add (Built.basis j)

theorem Built.vector (s : Finset J) (c : J → ℕ) :
    Built K v (∑ j ∈ s, c j • v j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Built.nil
  | @insert i s hi ih => rw [sum_insert hi]; exact (Built.multiple _ _).add ih

variable {p : ℕ} [Fact p.Prime]

theorem diff_power (x : H) (e : ℕ) (h : (p^e) • x = 0) :
    diff (ZMod p) x ^ (p^e) = 0 := by
  let : CharP (AddMonoidAlgebra (ZMod p) H) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  rw [diff,sub_pow_char_pow,single_pow,h,one_pow,one_pow,one_def,sub_self]

theorem from_generators (ι : Type*) (v : J → H) (e : J → ℕ)
    (powers : ∀ j, (p ^ e j) • v j = 0)
    (span : ∀ x : H, ∃ c : J → ℕ, (∑ j, c j • v j) = x) :
    Ceiling (ZMod p) ι H ((∑ j, (p ^ e j - 1))+1) := by
  have all (x : H) : Built (ZMod p) v x := by
    obtain ⟨c,rfl⟩ := span x
    exact Built.vector _ _
  intro u s size x
  exact longer (q := fun j => p ^ e j) (fun j => diff (ZMod p) (v j))
    (fun j => diff_power _ _ (powers j)) (by omega) _ (fun i => diff (ZMod p) (u i))
    (all x) (fun i => all (u i))

end PacketSum

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace PacketSum

open AddMonoidAlgebra

variable {H ι : Type*} [AddCommGroup H] {K : Type*} [CommRing K]
variable {u : ι → H} {s t : Finset ι} {i j : ι} {x y : H} {d : ℕ}

theorem moment (χ : H →+ K) (u : ι → H) (s : Finset ι) (x : H) :
    χ x * (table K u s).coeff x =
      ∑ i ∈ s, -χ (u i) * (table K u (s.erase i)).coeff (-u i+x) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [sum_empty,empty_coeff]
    by_cases h : 0 = x
    · rw [← h,map_zero,zero_mul]
    rw [ite_eq_right h,mul_zero]
  | @insert i s hi ih =>
    rw [insert_table hi,coeff_diff,sum_insert hi,erase_insert hi]
    have parts : (∑ j ∈ s, -χ (u j) *
        (table K u ((insert i s).erase j)).coeff (-u j+x)) =
        χ x * (table K u s).coeff x - χ (-u i+x) * (table K u s).coeff (-u i+x) := by
      rw [ih x,ih (-u i+x),← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have ne : j ≠ i := by rintro rfl; exact hi hj
      rw [erase_insert_of_ne ne.symm,insert_table (fun h => hi (mem_of_mem_erase h)),coeff_diff,add_left_comm (-u i) (-u j) x,mul_sub]
    rw [parts,map_add χ,map_neg χ]
    ring

theorem Ceiling.distinguish (b : Ceiling K ι H d) (χ : H →+ K)
    (h : Avoids u s) (size : d ≤ s.card+1)
    (stable : ∀ i ∈ s, ∀ z : H, (table K u (s.erase i)).coeff (-x+z) =
      (table K u (s.erase i)).coeff (-y+z)) :
    χ x = χ y := by
  have w : χ (-x) = χ (-y) := by
    calc
      _ = χ (-x)*(table K u s).coeff (-x) := by rw [b.constant h size,mul_one]
      _ = χ (-y)*(table K u s).coeff (-y) := by
        rw [moment,moment]
        exact sum_congr rfl fun i hi => by
          rw [add_comm (-u i) (-x),add_comm (-u i) (-y),stable i hi]
      _ = χ (-y) := by rw [b.constant h size,mul_one]
  rwa [map_neg,map_neg,neg_inj] at w

theorem Ceiling.another (b : Ceiling K ι H d) (hi : i ∉ s)
    (size : d ≤ s.card+2) (h : Avoids u s)
    (avoid : ∀ t ⊆ s, (∑ j ∈ t, u j) ≠ -x) (z : H) :
    (table K u s).coeff z - (table K u s).coeff (-x+z) = 1 := by
  let v := Function.update u i x
  have same : ∀ j ∈ s, v j = u j := fun j hj =>
    Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  have fix : table K v s = table K u s :=
    prod_congr rfl fun j hj => by rw [same j hj]
  have new : table K v (insert i s) = diff K x * table K u s := by
    rw [insert_table hi,fix,show v i = x from Function.update_self ..]
  have drop : (table K u s).coeff (-x) = 0 := by
    by_contra bad
    obtain ⟨t,ts,eq⟩ := trace_nonzero bad
    exact avoid t ts eq
  have eq := b v (insert i s) (by rw [card_insert_of_notMem hi]; omega) z
  rw [new] at eq
  have w := congrArg (fun f : AddMonoidAlgebra K H => f.coeff z) eq
  change (diff K z * (diff K x * table K u s)).coeff z = (0 : AddMonoidAlgebra K H).coeff z at w
  rw [coeff_diff,neg_add_cancel,coeff_diff,coeff_diff,add_zero,h.at_zero,drop,sub_zero,
    coeff_zero,Finsupp.zero_apply] at w
  exact sub_eq_zero.mp w

end PacketSum

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {s t u v w : Finset ι} {p : ι → G} {q : ι → H}
variable {B D : Finset (Finset ι)}

theorem missing_one [Fintype H] {z : ι → H}
    (zeroFree : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, z i) ≠ 0)
    (large : Fintype.card H ≤ s.card+2) {x y : H}
    (avoidX : ∀ t ⊆ s, (∑ i ∈ t, z i) ≠ -x)
    (avoidY : ∀ t ⊆ s, (∑ i ∈ t, z i) ≠ -y) : x = y := by
  obtain ⟨R,count,sub⟩ := distinct_sums zeroFree
  have mx : -x ∉ R := by
    intro h
    obtain ⟨t,ts,e⟩ := sub _ h
    exact avoidX t ts e
  have my : -y ∉ R := by
    intro h
    obtain ⟨t,ts,e⟩ := sub _ h
    exact avoidY t ts e
  by_contra ne
  have miss : -x ∉ insert (-y) R := fun h =>
    (mem_insert.mp h).elim (fun a => ne (neg_injective a)) mx
  have h := card_le_univ (insert (-x) (insert (-y) R))
  rw [card_insert_of_notMem miss,card_insert_of_notMem my,count] at h
  omega

namespace Packets

variable (b : Packets p s B) (a : Atom (fun i => (p i,q i)) s)
include b a

theorem avoid (ds : D ⊆ B) (vs : v ⊆ s) (ne : v.Nonempty)
    (zero : ∑ i ∈ v, p i = 0) (sep : Disjoint (D.biUnion id) v)
    (miss : ∃ i ∈ s, i ∉ D.biUnion id ∧ i ∉ v) :
    (∑ z ∈ D, ∑ i ∈ z, q i) ≠ -(∑ i ∈ v, q i) := by
  intro eq
  have pair : (D : Set (Finset ι)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr ds) b.separate
  have sub : D.biUnion id ⊆ s := biUnion_subset.mpr fun z hz => b.sub (ds hz)
  have full : D.biUnion id ∪ v = s := by
    apply a.least _ (union_subset sub vs) (ne.mono subset_union_right)
    rw [pair_zero,sum_union sep,sum_union sep,sum_biUnion pair,sum_biUnion pair]
    simp only [id_eq]
    constructor
    · rw [sum_eq_zero fun z hz => (b.small z (ds hz)).zero,zero,add_zero]
    · rw [eq,neg_add_cancel]
  obtain ⟨i,hi,no,out⟩ := miss
  exact (mem_union.mp (full.symm ▸ hi : i ∈ D.biUnion id ∪ v)).elim no out

theorem two_packets [Fintype H] (size : Fintype.card H ≤ B.card)
    (ht : t ∈ B) (hu : u ∈ B) (ne : t ≠ u)
    (small : v ⊆ t ∪ u) (non : v.Nonempty) (partialSet : ∃ i ∈ t ∪ u, i ∉ v)
    (zero : ∑ i ∈ v, p i = 0) : (∑ i ∈ t, q i) = ∑ i ∈ v, q i := by
  let F := (B.erase t).erase u
  have fb : F ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have tf : t ∉ F := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have uf : u ∉ F := notMem_erase _ _
  have free : ∀ D ⊆ F, D.Nonempty → (∑ z ∈ D, ∑ i ∈ z, q i) ≠ 0 := by
    intro D df hit z
    have full := (b.labels a).least D (df.trans fb) hit z
    exact tf (df (full.symm ▸ ht))
  have card : Fintype.card H ≤ F.card+2 := by
    have e := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hu⟩)
    have k := card_erase_add_one ht
    unfold F; omega
  have sep (D : Finset (Finset ι)) (df : D ⊆ F) : Disjoint (D.biUnion id) (t ∪ u) := by
    apply disjoint_left.mpr
    intro i hi mem
    obtain ⟨z,hz,iz⟩ := mem_biUnion.mp hi
    rcases mem_union.mp mem with it|iu
    · exact disjoint_left.mp (b.separate (fb (df hz)) ht (fun e => tf (e ▸ df hz))) iz it
    · exact disjoint_left.mp (b.separate (fb (df hz)) hu (fun e => uf (e ▸ df hz))) iz iu
  have all := union_subset (b.sub ht) (b.sub hu)
  apply missing_one free card
  · intro D df
    apply b.avoid a (df.trans fb) (b.sub ht) (b.small _ ht).nonempty (b.small _ ht).zero
      (disjoint_of_subset_right subset_union_left (sep D df))
    obtain ⟨i,iu⟩ := (b.small _ hu).nonempty
    exact ⟨i,b.sub hu iu,fun h => disjoint_left.mp (sep _ df) h (mem_union_right _ iu),
      fun it => disjoint_left.mp (b.separate ht hu ne) it iu⟩
  · intro D df
    apply b.avoid a (df.trans fb) (small.trans all) non zero
      (disjoint_of_subset_right small (sep D df))
    obtain ⟨i,hi,miss⟩ := partialSet
    exact ⟨i,all hi,fun h => disjoint_left.mp (sep _ df) h hi,miss⟩

end Packets

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Packets

open PacketSum

variable {ι G H K : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing K]
variable {s t u : Finset ι} {p : ι → G} {q : ι → H}
variable {B : Finset (Finset ι)} {d : ℕ} {i j k : ι}

variable (b : Packets p s B) (a : Atom (fun i => (p i,q i)) s)

include b a

theorem leaves_free (ht : t ∈ B) : Avoids (fun v : Finset ι => ∑ j ∈ v, q j) (B.erase t) := by
  intro D sub live zero
  have full := (b.labels a).least _ (sub.trans (erase_subset _ _)) live zero
  exact notMem_erase t B (sub (full.symm ▸ ht))

theorem swap_allowed (ht : t ∈ B) (hu : u ∈ B.erase t)
    (hi : i ∈ t) (hk : k ∈ u) (same : p i = p k)
    (D : Finset (Finset ι)) (sub : D ⊆ (B.erase t).erase u) :
    (∑ z ∈ D, ∑ h ∈ z, q h) ≠ -((∑ h ∈ u.erase k, q h)+q i) := by
  obtain ⟨ne,bu⟩ := mem_erase.mp hu
  have sep := b.separate bu ht ne
  have iu : i ∉ u := fun h => disjoint_left.mp sep h hi
  have ik : i ∉ u.erase k := fun h => iu (mem_of_mem_erase h)
  have ki : k ≠ i := by rintro rfl; exact iu hk
  have db : D ⊆ B := sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have dis : Disjoint (D.biUnion id) (t ∪ u) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨v,hv,jv⟩ := mem_biUnion.mp hj
    obtain ⟨nvu,hv'⟩ := mem_erase.mp (sub hv)
    have nvt := (mem_erase.mp hv').1
    rcases mem_union.mp h with jt|ju
    · exact disjoint_left.mp (b.separate (db hv) ht nvt) jv jt
    exact disjoint_left.mp (b.separate (db hv) bu nvu) jv ju
  have su : insert i (u.erase k) ⊆ t ∪ u :=
    insert_subset (mem_union_left _ hi) ((erase_subset _ _).trans subset_union_right)
  have z : (∑ j ∈ insert i (u.erase k), p j) = 0 := by
    rw [sum_insert ik,add_comm,same,sum_erase_add _ _ hk,(b.small _ bu).zero]
  have h := b.avoid a db (su.trans (union_subset (b.sub ht) (b.sub bu))) (insert_nonempty i _)
    z (disjoint_of_subset_right su dis) (by
      refine ⟨k,b.sub bu hk,fun h => disjoint_left.mp dis h (mem_union_right _ hk),?_⟩
      intro m
      exact (mem_insert.mp m).elim ki (notMem_erase _ _))
  rwa [sum_insert ik,add_comm (q i)] at h

theorem image_inside (c : Ceiling K (Finset ι) H d) (χ : H →+ K) (size : d ≤ B.card)
    (ht : t ∈ B) (hi : i ∈ t) (hj : j ∈ t) (same : p i = p j)
    (every : ∀ u ∈ B, ∃ k ∈ u, p k = p i) : χ (q i) = χ (q j) := by
  have len : d ≤ (B.erase t).card+1 := by rw [card_erase_add_one ht]; exact size
  apply c.distinguish χ (b.leaves_free a ht) len
  intro u hu x
  obtain ⟨k,hk,h⟩ := every u (mem_of_mem_erase hu)
  have large : d ≤ ((B.erase t).erase u).card+2 := by
    have := card_erase_add_one hu
    omega
  let m := ∑ w ∈ u.erase k, q w
  have l := c.another (notMem_erase u (B.erase t)) large
    (u := fun v : Finset ι => ∑ j ∈ v, q j)
    (fun D sub => b.leaves_free a ht D (sub.trans (erase_subset _ _)))
    (b.swap_allowed a ht hu hi hk h.symm) (m+x)
  have r := c.another (notMem_erase u (B.erase t)) large
    (u := fun v : Finset ι => ∑ j ∈ v, q j)
    (fun D sub => b.leaves_free a ht D (sub.trans (erase_subset _ _)))
    (b.swap_allowed a ht hu hj hk (same.symm.trans h.symm)) (m+x)
  have eq := sub_right_inj.mp (l.trans r.symm)
  rw [show -((∑ w ∈ u.erase k, q w)+q i)+(m+x) = -q i+x by unfold m; abel,
      show -((∑ w ∈ u.erase k, q w)+q j)+(m+x) = -q j+x by unfold m; abel] at eq
  rw [show (fun v w : Finset ι => Classical.propDecidable (v = w)) =
    (inferInstance : DecidableEq (Finset ι)) from Subsingleton.elim _ _]
  exact eq

end Packets

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

open PacketSum

variable {ι G H K : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing K]
variable {s t u : Finset ι} {p : ι → G} {q : ι → H}
variable {B : Finset (Finset ι)} {d : ℕ} {i j k : ι}

theorem Atom.reindex (a : Atom p t) (f : Equiv.Perm ι)
    (stay : ∀ k ∈ t, p (f k) = p k) : Atom p (t.image f) := by
  have eq (v : Finset ι) (sub : v ⊆ t) :
      (∑ i ∈ v.image f, p i) = ∑ i ∈ v, p i := by
    rw [sum_image f.injective.injOn]
    exact sum_congr rfl fun k hk => stay k (sub hk)
  refine ⟨image_nonempty.mpr a.nonempty,(eq t (Subset.refl _)).trans a.zero,?_⟩
  intro w sub live zero
  obtain ⟨v,vt,rfl⟩ := subset_image_iff.mp sub
  rw [eq v vt] at zero
  rw [a.least _ vt (image_nonempty.mp live) zero]

theorem together (z : ∑ i ∈ s, p i = 0) (hi : i ∈ s) (hj : j ∈ s) (same : p i = p j)
    (more : ∀ u ⊆ s, Atom p u → ∃ k ∈ u, k ≠ i ∧ p k = p i) :
    ∃ t ⊆ s, i ∈ t ∧ j ∈ t ∧ Atom p t := by
  obtain ⟨t,ts,it,a⟩ := marked z hi
  by_cases jt : j ∈ t
  · exact ⟨t,ts,it,jt,a⟩
  obtain ⟨k,hk,ki,pk⟩ := more _ ts a
  let f := Equiv.swap k j
  have fixed (l : ι) (hl : l ∈ t) (ne : l ≠ k) : f l = l :=
    Equiv.swap_apply_of_ne_of_ne ne (by rintro rfl; exact jt hl)
  have go : f k = j := Equiv.swap_apply_left _ _
  refine ⟨t.image f,?_,mem_image.mpr ⟨i,it,fixed i it ki.symm⟩,mem_image.mpr ⟨k,hk,go⟩,
    a.reindex f ?_⟩
  · intro x h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    by_cases ne : l = k
    · rwa [ne,go]
    rw [fixed _ hl ne]
    exact ts hl
  · intro l hl
    by_cases ne : l = k
    · rw [ne,go,pk,same]
    rw [fixed _ hl ne]

theorem common_image (a : Atom (fun i => (p i,q i)) s)
    (c : Ceiling K (Finset ι) H d) (χ : H →+ K)
    (size : ∀ B, Packets p s B → d ≤ B.card)
    (hi : i ∈ s) (hj : j ∈ s) (same : p i = p j)
    (more : ∀ u ⊆ s, Atom p u → ∃ k ∈ u, k ≠ i ∧ p k = p i) :
    χ (q i) = χ (q j) := by
  have z := ((pair_zero _ _ _).mp a.zero).1
  obtain ⟨t,ts,it,jt,h⟩ := together z hi hj same more
  obtain ⟨C,b,ht⟩ := packets_with z ts h
  apply b.image_inside a c χ (size _ b) ht it jt same
  intro v hv
  obtain ⟨k,hk,_,eq⟩ := more v (b.sub hv) (b.small _ hv)
  exact ⟨k,hk,eq⟩

theorem cover_after [Nontrivial K] {u : ι → H} (h : Atom u s)
    (c : Ceiling K ι H d) (size : d ≤ s.card) (hi : i ∈ s) (x : H) :
    ∃ t ⊆ s.erase i, (∑ j ∈ t, u j) = x := by
  have free : Avoids u (s.erase i) := by
    intro t ts nt zero
    have e := h.least _ (ts.trans (erase_subset _ _)) nt zero
    exact notMem_erase i s (ts (e.symm ▸ hi))
  have v := c.constant free (by rw [card_erase_add_one hi]; exact size) x
  exact trace_nonzero (v.symm ▸ one_ne_zero : (table K u (s.erase i)).coeff x ≠ 0)

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

open PacketSum

variable {ι G H K : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing K]
variable {s t u : Finset ι} {p : ι → G} {q : ι → H}
variable {B : Finset (Finset ι)} {d : ℕ} {i j k : ι}

def Separates (K H : Type*) [CommRing K] [AddCommGroup H] :=
  ∀ x : H, ∃ χ : H →+ K, χ x = 0 ∧ ∃ y, χ y ≠ 0

theorem repeated_obstruction [Nontrivial K] (a : Atom (fun i => (p i,q i)) s)
    (c : Ceiling K (Finset ι) H d) (sep : Separates K H)
    (size : ∀ B, Packets p s B → d ≤ B.card)
    (more : ∀ i ∈ s, ∀ u ⊆ s, Atom p u → ∃ k ∈ u, k ≠ i ∧ p k = p i)
    (same : ∀ w : ι → K, (∀ i ∈ s, ∀ j ∈ s, p i = p j → w i = w j) →
      ∀ t ⊆ s, Atom p t → ∀ u ⊆ s, Atom p u → (∑ i ∈ t, w i) = ∑ i ∈ u, w i) :
    False := by
  obtain ⟨D,b⟩ := packets ((pair_zero _ _ _).mp a.zero).1
  have h := b.labels a
  obtain ⟨v,hv⟩ := h.nonempty
  obtain ⟨χ,z,y,bad⟩ := sep (∑ i ∈ v, q i)
  have eq : ∀ i ∈ s, ∀ j ∈ s, p i = p j → χ (q i) = χ (q j) :=
    fun i hi _ hj e => common_image a c χ size hi hj e (more i hi)
  have killed (t : Finset ι) (ht : t ∈ D) : χ (∑ i ∈ t, q i) = 0 := by
    rw [map_sum]
    rw [map_sum] at z
    exact (same (fun i => χ (q i)) eq t (b.sub ht) (b.small _ ht)
      v (b.sub hv) (b.small _ hv)).trans z
  obtain ⟨S,sub,hit⟩ := cover_after h c (size D b) hv y
  rw [show (fun v w : Finset ι => Classical.propDecidable (v = w)) =
    (inferInstance : DecidableEq (Finset ι)) from Subsingleton.elim _ _] at sub
  apply bad
  rw [← hit,map_sum]
  exact sum_eq_zero fun t ht => killed t (mem_of_mem_erase (sub ht))

theorem TagBound.strict_loss [Nontrivial K] {g : ι → ℤ} {W : ℤ} (h : TagBound p q g s d W)
    (c : Ceiling K (Finset ι) H d) (sep : Separates K H)
    (more : ∀ i ∈ s, ∀ u ⊆ s, Atom p u → ∃ k ∈ u, k ≠ i ∧ p k = p i)
    (same : ∀ w : ι → K, (∀ i ∈ s, ∀ j ∈ s, p i = p j → w i = w j) →
      ∀ t ⊆ s, Atom p t → ∀ u ⊆ s, Atom p u → (∑ i ∈ t, w i) = ∑ i ∈ u, w i) :
    (∑ i ∈ s, g i) ≤ ((d:ℤ)-1)*W := by
  by_contra! high
  refine repeated_obstruction h.atom c sep ?_ more same
  intro D b
  have le := h.cost b
  by_contra! lt
  have v := mul_le_mul_of_nonneg_right (show (D.card:ℤ) ≤ d-1 by omega) h.pos.le
  exact high.not_ge (le.1.trans v)

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace PacketSum

variable {J : Type*} {p : ℕ} {e : J → ℕ}

abbrev Box (p : ℕ) (e : J → ℕ) := (i : J) → ZMod (p ^ e i)

def length [Fintype J] (p : ℕ) (e : J → ℕ) := (∑ j, (p ^ e j - 1))+1

def unit (p : ℕ) (e : J → ℕ) (i : J) : Box p e := Pi.single i 1

theorem same (i : J) : unit p e i i = 1 := Pi.single_eq_same _ _

theorem other {i j : J} (h : i ≠ j) : unit p e j i = 0 := Pi.single_eq_of_ne h _

theorem period (i : J) : (p ^ e i) • unit p e i = 0 := by
  funext j
  rw [Pi.smul_apply,Pi.zero_apply]
  by_cases h : j = i
  · subst j
    rw [same,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [other h,smul_zero]

theorem expression [Fintype J] [Fact p.Prime] (x : Box p e) :
    (∑ i, (x i).val • unit p e i) = x := by
  funext j
  rw [Finset.sum_apply (M := fun k => ZMod (p ^ e k)) j univ (fun i => (x i).val • unit p e i),sum_eq_single j]
  · rw [Pi.smul_apply,same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  · intro i _ ne
    rw [Pi.smul_apply,other ne.symm,smul_zero]
  · exact fun absent => (absent (mem_univ _)).elim

theorem ceiling [Fintype J] (ι : Type*) (p : ℕ) [Fact p.Prime] (e : J → ℕ) :
    Ceiling (ZMod p) ι (Box p e) (length p e) :=
  from_generators ι (unit p e) e period (fun x => ⟨fun i => (x i).val,expression _⟩)

def project (p : ℕ) [Fact p.Prime] {e : J → ℕ} (i : J) (hi : 0 < e i) :
    Box p e →+ ZMod p where
  toFun x := ZMod.castHom (dvd_pow_self p hi.ne') (ZMod p) (x i)
  map_zero' := by rw [Pi.zero_apply,map_zero]
  map_add' a b := by rw [Pi.add_apply,map_add]

theorem separable [Fact p.Prime] {i j : J} (hi : 0 < e i) (hj : 0 < e j) (ne : i ≠ j) :
    Separates (ZMod p) (Box p e) := by
  let a := project p i hi
  let b := project p j hj
  have ai : a (unit p e i) = 1 := by
    change ZMod.castHom (dvd_pow_self p hi.ne') (ZMod p) (unit p e i i) = 1
    rw [same,map_one]
  have aj : a (unit p e j) = 0 := by
    change ZMod.castHom (dvd_pow_self p hi.ne') (ZMod p) (unit p e j i) = 0
    rw [other ne,map_zero]
  have bj : b (unit p e j) = 1 := by
    change ZMod.castHom (dvd_pow_self p hj.ne') (ZMod p) (unit p e j j) = 1
    rw [same,map_one]
  intro x
  by_cases z : a x = 0
  · exact ⟨a,z,unit p e i,by rw [ai]; exact one_ne_zero⟩
  let f : Box p e →+ ZMod p := {
    toFun := fun y => a x * b y - b x * a y
    map_zero' := by simp
    map_add' := fun u v => by rw [map_add,map_add]; ring }
  refine ⟨f,?_,unit p e j,?_⟩
  · change a x * b x - b x * a x = 0
    ring
  change a x * b (unit p e j) - b x * a (unit p e j) ≠ 0
  rwa [bj,aj,mul_zero,sub_zero,mul_one]

end PacketSum

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace PacketSum

theorem complete {ι H : Type} [AddCommGroup H] {s : Finset ι} {q : ι → H}
    (h : Avoids q s) : Attained H (s.card+1) := by
  let v : Option ι → H := fun x => Option.elim x (-(∑ i ∈ s, q i)) q
  let A := s.image (some : ι → Option ι)
  have out : none ∉ A := by simp [A]
  let B := insert none A
  have zero : (∑ i ∈ B, v i) = 0 := by
    rw [show B = insert none A from rfl,sum_insert out,show A = s.image some from rfl,
      sum_image (fun _ _ _ _ h => Option.some.inj h)]
    exact neg_add_cancel _
  have miss (t : Finset (Option ι)) (sub : t ⊆ B) (absent : none ∉ t)
      (z : (∑ i ∈ t, v i) = 0) : t = ∅ := by
    have small : t ⊆ A := by
      intro i hi
      exact (mem_insert.mp (sub hi)).resolve_left (by rintro rfl; exact absent hi)
    by_contra bad
    have ne := nonempty_iff_ne_empty.mpr bad
    obtain ⟨u,us,rfl⟩ := subset_image_iff.mp small
    rw [sum_image (fun _ _ _ _ h => Option.some.inj h)] at z
    exact h u us (image_nonempty.mp ne) z
  refine ⟨Option ι,B,v,⟨insert_nonempty _ _,zero,?_⟩,?_⟩
  · intro t sub live z
    have inside : none ∈ t := by
      by_contra no
      exact live.ne_empty (miss _ sub no z)
    have empty := miss (B \ t) sdiff_subset (by
      intro e
      exact (mem_sdiff.mp e).2 inside) (by
        have rem := remove_zero sub zero z
        rw [show (fun x y : Option ι => Classical.propDecidable (x=y)) =
            (inferInstance : DecidableEq (Option ι)) from Subsingleton.elim _ _] at rem
        exact rem)
    exact Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp empty)
  · rw [show B = insert none A from rfl,card_insert_of_notMem out]
    exact congrArg (·+1) (card_image_of_injective _ (fun _ _ h => Option.some.inj h))

variable {J : Type} [Fintype J] (p : ℕ) [Fact p.Prime] (e : J → ℕ)

theorem cap : Cap (Box p e) (length p e) :=
  fun ι _ _ a => (ceiling ι p e).bound (by unfold length; omega) a

omit [Fact p.Prime] in
theorem attained : Attained (Box p e) (length p e) := by
  let I := Σ j, Fin (p ^ e j - 1)
  let v : I → Box p e := fun i => unit p e i.1
  have size : (univ : Finset I).card+1 = length p e := by
    simp only [card_univ,I,Fintype.card_sigma,Fintype.card_fin,length]
  rw [← size]
  apply complete (q := v)
  intro t _ live zero
  obtain ⟨i,hi⟩ := live
  let j := i.1
  let S := t.filter (fun r => r.1 = j)
  have pos : 0 < S.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have small : S.card ≤ p^e j - 1 := by
    let f : Fin (p ^ e j - 1) → I := fun a => ⟨j,a⟩
    have sub : S ⊆ univ.image f := by
      rintro ⟨k,a⟩ hk
      have z : k = j := (mem_filter.mp hk).2
      subst k
      exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
  have eq : (∑ r ∈ t, v r) j = (S.card : ZMod (p^e j)) := by
    rw [Finset.sum_apply (M := fun k => ZMod (p ^ e k)) j t v]
    calc
      _ = ∑ r ∈ t, if r.1 = j then (1 : ZMod (p^e j)) else 0 := by
        apply sum_congr rfl
        intro r _
        change unit p e r.1 j = _
        split
        · rename_i z
          rw [z,same]
        · rename_i z
          exact other (Ne.symm z)
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [zero,Pi.zero_apply,eq_comm,ZMod.natCast_eq_zero_iff] at eq
  have := Nat.le_of_dvd pos eq
  omega

end PacketSum

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

open PacketSum

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {w : G →+ ℤ} {f : ι → G} {π : G →+ Q} {g : G}
variable {s t u : Finset ι} {c k : ℤ} {d : ℕ}

structure Axis (w : G →+ ℤ) (g : G) (π : G →+ Q) : Prop where
  pos : 0 < w g
  kernel : ∀ z, π z = 0 ↔ ∃ j : ℤ, z = j • g

structure Span (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) : Prop where
  nonneg : 0 ≤ c
  total : (∑ i ∈ s, f i) = c • g
  fill : ∀ j : ℤ, 0 ≤ j → j ≤ c → ∃ t ⊆ s, (∑ i ∈ t, f i) = j • g

theorem short (cap : Cap Q d) {q : ι → Q} (free : Avoids q s) : s.card < d := by
  obtain ⟨α,b,a,h,n⟩ := complete free
  have := cap α b a h
  omega

theorem Axis.vanish (a : Axis w g π) : π g = 0 :=
  (a.kernel g).mpr ⟨1,(one_zsmul g).symm⟩

theorem Span.weight (h : Span f s g c) (w : G →+ ℤ) :
    ∑ i ∈ s, w (f i) = c*w g := by
  rw [← map_sum,h.total,map_zsmul,zsmul_eq_mul,Int.cast_id]

theorem Span.uniform (h : ∀ i ∈ s, f i = g) : Span f s g s.card := by
  have part (t : Finset ι) (sub : t ⊆ s) : (∑ i ∈ t, f i) = (t.card:ℤ) • g := by
    rw [sum_congr rfl (fun i hi => h i (sub hi)),sum_const,natCast_zsmul]
  refine ⟨by omega,part _ Subset.rfl,?_⟩
  intro j lo hi
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq (show j.toNat ≤ s.card by omega)
  exact ⟨t,sub,by rw [part t sub,size,Int.toNat_of_nonneg lo]⟩

theorem Span.extend (h : Span f s g c) (dis : Disjoint s t) (e : (∑ i ∈ t, f i) = k • g)
    (lo : 0 < k) (hi : k ≤ c+1) : Span f (s ∪ t) g (c+k) := by
  have := h.nonneg
  refine ⟨by omega,by rw [sum_union dis,h.total,e,add_smul],?_⟩
  intro j j0 top
  by_cases small : j ≤ c
  · obtain ⟨u,sub,z⟩ := h.fill j j0 small
    exact ⟨u,sub.trans subset_union_left,z⟩
  obtain ⟨u,sub,z⟩ := h.fill (j-k) (by omega) (by omega)
  refine ⟨u ∪ t,union_subset_union sub Subset.rfl,?_⟩
  rw [sum_union (disjoint_of_subset_left sub dis),z,e,← add_smul,sub_add_cancel]

theorem Axis.coeff (a : Axis w g π) (z : (∑ i ∈ t, π (f i)) = 0)
    (lo : 0 < ∑ i ∈ t, w (f i)) (hi : (∑ i ∈ t, w (f i)) ≤ (c+1)*w g) :
    ∃ k : ℤ, (∑ i ∈ t, f i) = k • g ∧ 0 < k ∧ k ≤ c+1 := by
  rw [← map_sum] at z
  obtain ⟨k,e⟩ := (a.kernel _).mp z
  rw [← map_sum,e,map_zsmul,zsmul_eq_mul,Int.cast_id] at lo hi
  exact ⟨k,e,(mul_pos_iff_of_pos_right a.pos).mp lo,(mul_le_mul_iff_left₀ a.pos).mp hi⟩

theorem Span.forbid (h : Span f t g c) (a : Axis w g π) (atom : Atom f s)
    (sub : t ⊆ s) (out : u ⊆ s \ t) (miss : ¬s \ t ⊆ u)
    (z : (∑ i ∈ u, π (f i)) = 0)
    (lo : -(c*w g) ≤ ∑ i ∈ u, w (f i)) (hi : (∑ i ∈ u, w (f i)) < 0) : False := by
  rw [← map_sum] at z
  obtain ⟨j,e⟩ := (a.kernel _).mp z
  rw [← map_sum,e,map_zsmul,zsmul_eq_mul,Int.cast_id] at lo hi
  have pos := a.pos
  have jl := (mul_le_mul_iff_left₀ pos).mp (show -c*w g ≤ j*w g by rwa [neg_mul])
  have ju : j < 0 := (mul_lt_mul_iff_left₀ pos).mp (by rwa [zero_mul])
  obtain ⟨v,vt,ev⟩ := h.fill (-j) (by omega) (by omega)
  have dis := disjoint_of_subset_right vt (disjoint_of_subset_left out sdiff_disjoint)
  have ne : u.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro empty
    have bad := congrArg w e
    rw [empty,sum_empty,map_zero,map_zsmul,zsmul_eq_mul,Int.cast_id] at bad
    omega
  have full := atom.least (u ∪ v) (union_subset (out.trans sdiff_subset) (vt.trans sub))
    (ne.mono subset_union_left) (by rw [sum_union dis,e,ev,neg_smul,add_neg_cancel])
  apply miss
  intro i hi
  exact (mem_union.mp (show i ∈ u ∪ v by rw [full]; exact (mem_sdiff.mp hi).1)).resolve_right
    (fun hv => (mem_sdiff.mp hi).2 (vt hv))

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ}
variable {s r t u v : Finset ι}

def flip (r t : Finset ι) : Finset ι := (r \ t) ∪ (t \ r)

def change (f : ι → G) (r : Finset ι) (i : ι) : G :=
  if i ∈ r then -f i else f i

theorem flip_sub (rs : r ⊆ s) (ts : t ⊆ s) : flip r t ⊆ s :=
  union_subset (sdiff_subset.trans rs) (sdiff_subset.trans ts)

theorem flip_back (r t : Finset ι) : flip r (flip r t) = t := by
  ext i
  simp only [flip,mem_union,mem_sdiff]
  tauto

theorem flip_value (f : ι → G) (r t : Finset ι) :
    (∑ i ∈ flip r t, f i) = (∑ i ∈ r, f i) + ∑ i ∈ t, change f r i := by
  have dis : Disjoint (r \ t) (t \ r) :=
    disjoint_of_subset_right sdiff_subset sdiff_disjoint
  have e : t \ (t ∩ r) = t \ r := by ext; simp only [mem_sdiff,mem_inter]; tauto
  have a : r \ (t ∩ r) = r \ t := by ext; simp only [mem_sdiff,mem_inter]; tauto
  have one := sum_sdiff (f := change f r) (show t ∩ r ⊆ t from inter_subset_left)
  have two := sum_sdiff (f := f) (show t ∩ r ⊆ r from inter_subset_right)
  rw [e] at one
  rw [a] at two
  have pos : (∑ i ∈ t \ r, change f r i) = ∑ i ∈ t \ r, f i :=
    sum_congr rfl (fun i hi => ite_eq_right (mem_sdiff.mp hi).2)
  have neg : (∑ i ∈ t ∩ r, change f r i) = -(∑ i ∈ t ∩ r, f i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i hi => ite_eq_left (mem_inter.mp hi).2)
  rw [flip,sum_union dis,← one,← two,pos,neg]
  abel

theorem flip_between (f : ι → G) (r t : Finset ι) :
    (∑ i ∈ flip r t, change f r i) = (∑ i ∈ t, f i) - ∑ i ∈ r, f i := by
  have e := flip_value f r (flip r t)
  rw [flip_back] at e
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm,← e])

theorem flip_gain (rs : r ⊆ s) (ts : t ⊆ s)
    (same : π (∑ i ∈ t, f i) = π (∑ i ∈ r, f i))
    (more : w (∑ i ∈ r, f i) < w (∑ i ∈ t, f i)) :
    ∃ u ⊆ s, Atom (fun i => π (change f r i)) u ∧ 0 < w (∑ i ∈ u, change f r i) := by
  have z : (∑ i ∈ flip r t, π (change f r i)) = 0 := by
    rw [← map_sum,flip_between,map_sub,same,sub_self]
  have pos : 0 < ∑ i ∈ flip r t, w (change f r i) := by
    rw [← map_sum,flip_between,map_sub]
    omega
  obtain ⟨u,hu,b,up⟩ := profitable z pos
  rw [← map_sum] at up
  exact ⟨u,hu.trans (flip_sub rs ts),b,up⟩

theorem flip_only (a : Atom (fun i => π (change f r i)) s)
    (rs : r ⊆ s) (ts : t ⊆ s)
    (same : π (∑ i ∈ t, f i) = π (∑ i ∈ r, f i)) :
    t = r ∨ t = flip r s := by
  have z : (∑ i ∈ flip r t, π (change f r i)) = 0 := by
    rw [← map_sum,flip_between,map_sub,same,sub_self]
  rcases (flip r t).eq_empty_or_nonempty with h|h
  · left
    calc
      t = flip r (flip r t) := (flip_back ..).symm
      _ = r := by rw [h]; simp [flip]
  · right
    exact (flip_back r t).symm.trans (congrArg (flip r) (a.least _ (flip_sub rs ts) h z))

theorem change_restrict (f : ι → G) (r s : Finset ι) (sub : u ⊆ s) :
    (∑ i ∈ u, change f (s ∩ r) i) = ∑ i ∈ u, change f r i := by
  exact sum_congr rfl fun i hi => by simp [change,sub hi]

theorem restrict_atom (a : Atom (fun i => π (change f r i)) s) :
    Atom (fun i => π (change f (s ∩ r) i)) s := by
  refine ⟨a.nonempty,?_,?_⟩
  · rw [← map_sum,change_restrict f r s Subset.rfl,map_sum]
    exact a.zero
  intro t ts ne z
  rw [← map_sum,change_restrict f r s ts,map_sum] at z
  exact a.least t ts ne z

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ} {g : G}
variable {s t : Finset ι} {c : ℤ}

def Bound (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (M : ℤ) : Prop :=
  ∀ t ⊆ s, ∀ r ⊆ t, Atom (fun i => π (change f r i)) t →
    w (∑ i ∈ t, change f r i) ≤ M

def Bridge (f : ι → G) (t : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (g : G) (c : ℤ) : Prop :=
  ∀ u ⊆ t, ∀ v ⊆ t, ∀ y : G, π (∑ i ∈ u, f i) = π y → π (∑ i ∈ v, f i) = π y →
    w (∑ i ∈ u, f i) ≤ w y → w y ≤ w (∑ i ∈ v, f i) + c*w g →
    ∃ b ⊆ t, ∃ j : ℤ, 0 ≤ j ∧ j ≤ c ∧ (∑ i ∈ b, f i) + j • g = y

theorem offset {a b : G} (ax : Axis w g π) (same : π a = π b) (lo : w a ≤ w b) :
    ∃ j : ℤ, 0 ≤ j ∧ a + j • g = b ∧ w a + j*w g = w b := by
  obtain ⟨j,e⟩ := (ax.kernel (b-a)).mp (by rw [map_sub,same,sub_self])
  have h : w a + j*w g = w b := by
    have := congrArg w e
    rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id] at this
    omega
  refine ⟨j,(mul_nonneg_iff_of_pos_right ax.pos).mp (by omega),?_,h⟩
  rw [← e]; abel

theorem Bound.bridge (b : Bound f s w π ((c+1)*w g)) (ax : Axis w g π)
    (ts : t ⊆ s) : Bridge f t w π g c := by
  intro u ut v vt y uy vy ul vh
  let D := t.powerset.filter fun r => π (∑ i ∈ r, f i) = π y ∧ w (∑ i ∈ r, f i) ≤ w y
  have mem (r : Finset ι) : r ∈ D ↔
      r ⊆ t ∧ π (∑ i ∈ r, f i) = π y ∧ w (∑ i ∈ r, f i) ≤ w y := by
    simp only [D,mem_filter,mem_powerset]
  obtain ⟨r,hr,best⟩ := exists_max_image D (fun r => w (∑ i ∈ r, f i))
    ⟨u,(mem u).mpr ⟨ut,uy,ul⟩⟩
  obtain ⟨rt,ry,rl⟩ := (mem r).mp hr
  obtain ⟨j,lo,e,val⟩ := offset ax ry rl
  refine ⟨r,rt,j,lo,?_,e⟩
  by_contra! bad
  have up := mul_le_mul_of_nonneg_right (show c+1 ≤ j by omega) ax.pos.le
  rw [add_mul,one_mul] at up
  have pos := ax.pos
  obtain ⟨a,at',atom,more⟩ := flip_gain rt vt (vy.trans ry.symm)
    (show w (∑ i ∈ r, f i) < w (∑ i ∈ v, f i) by omega)
  have jump := b a (at'.trans ts) (a ∩ r) inter_subset_left (restrict_atom atom)
  rw [change_restrict f r a Subset.rfl,add_mul,one_mul] at jump
  have z := atom.zero
  rw [← map_sum] at z
  have h := best (flip r a) ((mem _).mpr ⟨flip_sub rt at',
    by rw [flip_value,map_add,ry,z,add_zero],by rw [flip_value,map_add]; omega⟩)
  rw [flip_value,map_add] at h
  omega

theorem necessary (ax : Axis w g π) (hc : 0 ≤ c)
    (every : ∀ t ⊆ s, Bridge f t w π g c) : Bound f s w π ((c+1)*w g) := by
  intro t ts r rt atom
  by_contra! big
  let y := (∑ i ∈ r, f i) + (c+1) • g
  have same : π (∑ i ∈ r, f i) = π y := by
    dsimp only [y]
    rw [map_add,map_zsmul,ax.vanish,smul_zero,add_zero]
  have gain : w y = w (∑ i ∈ r, f i) + (c+1)*w g := by
    dsimp only [y]
    rw [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  have zero := atom.zero
  rw [← map_sum] at zero
  have cn := mul_nonneg hc ax.pos.le
  have pos := ax.pos
  rw [add_mul,one_mul] at big gain
  obtain ⟨b,bt,j,j0,le,hit⟩ := every t ts r rt (flip r t) (flip_sub rt Subset.rfl) y
    same (by rw [flip_value,map_add,zero,add_zero,same]) (by omega)
    (by rw [flip_value,map_add w _ (∑ i ∈ t, change f r i)]; omega)
  have proj := congrArg π hit
  rw [map_add,map_zsmul,ax.vanish,smul_zero,add_zero,← same] at proj
  have val := congrArg w hit
  rw [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at val
  rcases flip_only atom rt bt proj with e|e
  · rw [e] at val
    have := mul_le_mul_of_nonneg_right le pos.le
    omega
  · rw [e,flip_value,map_add] at val
    have := mul_nonneg j0 pos.le
    omega

theorem bridge_iff (ax : Axis w g π) (hc : 0 ≤ c) :
    (∀ t ⊆ s, Bridge f t w π g c) ↔ Bound f s w π ((c+1)*w g) :=
  ⟨necessary ax hc,fun b _ ts => b.bridge ax ts⟩

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ} {g y : G}
variable {s t b r : Finset ι}

def Hit (f : ι → G) (s : Finset ι) (y : G) : Prop :=
  ∃ t ⊆ s, (∑ i ∈ t, f i) = y

def Below (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (y : G) : Prop :=
  ∃ t ⊆ s, π (∑ i ∈ t, f i) = π y ∧ w (∑ i ∈ t, f i) ≤ w y

def Full (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (π : G →+ Q) : Prop :=
  ∀ y, Below f s w π y → Below f s w π ((∑ i ∈ s, f i) - y) → Hit f s y

theorem Hit.below (h : Hit f s y) (w : G →+ ℤ) (π : G →+ Q) : Below f s w π y := by
  obtain ⟨u,us,rfl⟩ := h
  exact ⟨u,us,rfl,le_rfl⟩

theorem rest {u : Finset ι} (sub : u ⊆ s) (f : ι → G) :
    (∑ i ∈ s \ u, f i) = (∑ i ∈ s, f i) - ∑ i ∈ u, f i :=
  eq_sub_iff_add_eq.mpr (sum_sdiff sub)

theorem Hit.complement (h : Hit f s y) : Hit f s ((∑ i ∈ s, f i) - y) := by
  obtain ⟨u,us,rfl⟩ := h
  exact ⟨s \ u,sdiff_subset,rest us f⟩

theorem Full.iff (h : Full f s w π) (y : G) :
    Hit f s y ↔ Below f s w π y ∧ Below f s w π ((∑ i ∈ s, f i) - y) :=
  ⟨fun e => ⟨e.below w π,e.complement.below w π⟩,fun e => h _ e.1 e.2⟩

theorem copies_value (same : ∀ i ∈ b, f i = g) :
    (∑ i ∈ b, f i) = (b.card:ℤ) • g := by
  rw [sum_congr rfl (fun i hi => same i hi),sum_const,natCast_zsmul]

theorem Hit.split (h : Hit f (t ∪ b) y) (same : ∀ i ∈ b, f i = g) :
    ∃ u ⊆ t, ∃ j : ℤ, 0 ≤ j ∧ j ≤ b.card ∧ (∑ i ∈ u, f i) + j • g = y := by
  obtain ⟨r,rs,rfl⟩ := h
  have small : r \ b ⊆ t := fun i hi =>
    (mem_union.mp (rs (mem_sdiff.mp hi).1)).resolve_right (mem_sdiff.mp hi).2
  have count := card_le_card (show r ∩ b ⊆ b from inter_subset_right)
  have total := sum_sdiff (f := f) (show r ∩ b ⊆ r from inter_subset_left)
  have eq : r \ (r ∩ b) = r \ b := by ext; simp only [mem_sdiff,mem_inter]; tauto
  rw [eq,copies_value (b := r ∩ b) (fun i hi => same i (mem_inter.mp hi).2)] at total
  exact ⟨_,small,_,by omega,by omega,total⟩

theorem Below.drop (h : Below f (t ∪ b) w π y) (ax : Axis w g π)
    (same : ∀ i ∈ b, f i = g) : Below f t w π y := by
  obtain ⟨r,rs,eq,le⟩ := h
  obtain ⟨u,ut,j,hj,_,e⟩ := Hit.split (show Hit f (t ∪ b) (∑ i ∈ r, f i) from ⟨r,rs,rfl⟩) same
  rw [← e,map_add,map_zsmul,ax.vanish,smul_zero,add_zero] at eq
  rw [← e,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at le
  have := mul_nonneg hj ax.pos.le
  exact ⟨u,ut,eq,by omega⟩

theorem Bridge.full (h : Bridge f t w π g b.card) (ax : Axis w g π)
    (same : ∀ i ∈ b, f i = g) (dis : Disjoint t b) : Full f (t ∪ b) w π := by
  intro y lo hi
  obtain ⟨u,ut,uy,low⟩ := lo.drop ax same
  obtain ⟨r,rt,ry,high⟩ := hi.drop ax same
  rw [sum_union dis,copies_value same,map_sub,map_add,map_zsmul,ax.vanish,smul_zero,add_zero] at ry
  rw [sum_union dis,copies_value same,map_sub,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at high
  obtain ⟨v,vt,k,hk,top,e⟩ := h u ut (t \ r) sdiff_subset y uy
    (by rw [rest rt,map_sub,ry,sub_sub_cancel]) low (by rw [rest rt,map_sub]; omega)
  obtain ⟨a,ab,ea⟩ := (Span.uniform same).fill k hk top
  exact ⟨v ∪ a,union_subset_union vt ab,by
    rw [sum_union (disjoint_of_subset_left vt (disjoint_of_subset_right ab dis)),ea,e]⟩

theorem Full.bridge (h : Full f (t ∪ b) w π) (ax : Axis w g π)
    (same : ∀ i ∈ b, f i = g) (dis : Disjoint t b) : Bridge f t w π g b.card := by
  intro u ut v vt y uy vy lo hi
  apply Hit.split _ same
  apply h y ⟨u,ut.trans subset_union_left,uy,lo⟩
  refine ⟨t \ v,sdiff_subset.trans subset_union_left,?_,?_⟩
  · rw [rest vt,sum_union dis,copies_value same,map_sub,map_sub,map_add,map_zsmul,
      ax.vanish,smul_zero,add_zero,vy]
  rw [rest vt,sum_union dis,copies_value same,map_sub,map_sub,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  omega

theorem full_iff (ax : Axis w g π) (same : ∀ i ∈ b, f i = g) (dis : Disjoint s b) :
    (∀ t ⊆ s, Full f (t ∪ b) w π) ↔ Bound f s w π (((b.card:ℤ)+1)*w g) := by
  rw [← bridge_iff ax (Int.natCast_nonneg _)]
  exact ⟨fun h t ts => (h t ts).bridge ax same (disjoint_of_subset_left ts dis),
    fun h t ts => (h t ts).full ax same (disjoint_of_subset_left ts dis)⟩

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Fiber QuotaMoves.Tail

namespace QuotaMoves.Transfer

noncomputable section

variable {ι G : Type} [AddCommGroup G] {f : ι → G} {s b : Finset ι}
variable {w : G →+ ℤ} {g y : G} {p L c : ℤ}

def Can (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) (y : G) : Prop :=
  ∃ u ⊆ s, ∃ j : ℤ, 0 ≤ j ∧ j ≤ c ∧ (∑ i ∈ u, f i) + j • g = y

def total (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) :=
  (∑ i ∈ s, f i) + c • g

def Allowed (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (p : ℤ) : Prop :=
  ∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p

def Blocked (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) : Prop :=
  ∀ u ⊆ s, ∀ j : ℤ, 0 < j → j ≤ c+1 → (∑ i ∈ u, f i) ≠ j • g

def Limit (w : G →+ ℤ) (p : ℤ) (g : G) (c L : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → G), Allowed f s w p →
    Blocked f s g c → w (∑ i ∈ s, f i) < L + w g

def Stable (w : G →+ ℤ) (p : ℤ) (g : G) (c L : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → G), Allowed f s w p →
    ∀ y : G, w y + L ≤ w (total f s g c) → (Can f s g c y ↔ Can f s g (c+1) y)

theorem hit_iff (same : ∀ i ∈ b, f i = g) (dis : Disjoint s b) :
    Hit f (s ∪ b) y ↔ Can f s g b.card y := by
  refine ⟨fun h => h.split same,?_⟩
  rintro ⟨u,us,j,lo,hi,e⟩
  obtain ⟨v,vb,eq⟩ := (Span.uniform same).fill j lo hi
  exact ⟨u ∪ v,union_subset_union us vb,by
    rw [sum_union (disjoint_of_subset_right vb (disjoint_of_subset_left us dis)),eq,e]⟩

theorem Can.complement (h : Can f s g c y) : Can f s g c (total f s g c - y) := by
  obtain ⟨u,us,j,lo,hi,e⟩ := h
  exact ⟨s \ u,sdiff_subset,c-j,by omega,by omega,by
    rw [rest us,sub_smul,total,← e]; abel⟩

theorem complement_iff : Can f s g c (total f s g c - y) ↔ Can f s g c y :=
  ⟨fun h => by simpa only [sub_sub_cancel] using h.complement,Can.complement⟩

theorem Blocked.not_old (h : Blocked f s g c) : ¬ Can f s g c ((c+1) • g) := by
  rintro ⟨u,us,j,lo,hi,e⟩
  apply h u us (c+1-j) (by omega) (by omega)
  rw [sub_smul,← e,add_sub_cancel_right]

theorem new_hit (hc : 0 ≤ c) : Can f s g (c+1) ((c+1) • g) :=
  ⟨∅,empty_subset _,c+1,by omega,le_rfl,by simp⟩

theorem Limit.stable (h : Limit w p g c L) : Stable w p g c L := by
  intro α t v ok z gap
  constructor
  · rintro ⟨u,ut,j,lo,hi,e⟩
    exact ⟨u,ut,j,lo,by omega,e⟩
  rintro ⟨u,ut,j,lo,hi,e⟩
  by_cases small : j ≤ c
  · exact ⟨u,ut,j,lo,small,e⟩
  have eq : j = c+1 := by omega
  subst j
  have can : ¬ Blocked v (t \ u) g c := by
    intro bad
    have lt := h α _ v (fun i hi => ok i (mem_sdiff.mp hi).1) bad
    rw [rest ut,map_sub] at lt
    rw [← e,total,add_smul,one_smul,map_add,map_add,map_add] at gap
    omega
  unfold Blocked at can
  push Not at can
  obtain ⟨r,ru,k,k0,top,a⟩ := can
  have dis : Disjoint u r := disjoint_of_subset_right ru disjoint_sdiff
  refine ⟨u ∪ r,union_subset ut (ru.trans sdiff_subset),c+1-k,by omega,by omega,?_⟩
  rw [sum_union dis,a,add_assoc,← add_smul,add_sub_cancel,e]

theorem sharp_pair (hc : 0 ≤ c) (pos : 0 < w g) (bad : Blocked f s g c)
    (big : L + w g ≤ w (∑ i ∈ s, f i)) :
    ∃ t y : G, 0 < w t ∧ L ≤ w y ∧ t + y = total f s g c ∧
      ¬ Can f s g c t ∧ ¬ Can f s g c y ∧ Can f s g (c+1) t ∧ Can f s g (c+1) (y+g) := by
  let t := (c+1) • g
  let y := total f s g c - t
  have e : t+y = total f s g c := add_sub_cancel _ _
  have first : 0 < w t := by
    dsimp [t]
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
    exact mul_pos (by omega) pos
  have last : L ≤ w y := by
    dsimp [y,t,total]
    rw [add_smul,one_smul,map_sub,map_add,map_add]
    omega
  refine ⟨t,y,first,last,e,bad.not_old,fun k => bad.not_old (complement_iff.mp k),new_hit hc,?_⟩
  have eq : y+g = total f s g (c+1) - t := by
    dsimp [y,total]
    rw [add_smul,one_smul]
    abel
  rw [eq,complement_iff]
  exact new_hit hc

theorem stable_iff (hc : 0 ≤ c) (pos : 0 < w g) :
    Stable w p g c L ↔ Limit w p g c L := by
  refine ⟨?_,Limit.stable⟩
  intro h α s f ok bad
  by_contra! big
  obtain ⟨t,y,_,large,eq,no,_,yes,_⟩ := sharp_pair hc pos bad big
  exact no ((h α s f ok t (by rw [← eq,map_add]; omega)).mpr yes)

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {Q : Type} [AddCommGroup Q] {A B C : Finset Q}

theorem intersection (a : 0 ∈ A) (b : 0 ∈ B)
    (unique : ∀ x ∈ A, ∀ y ∈ B, x+y = 0 → y = 0)
    (closed : ∀ x ∈ A, x ≠ 0 → ∀ y ∈ B, x+y ∈ A) : A ∩ B = {0} := by
  ext t
  simp only [mem_inter,mem_singleton]
  refine ⟨?_,by rintro rfl; exact ⟨a,b⟩⟩
  rintro ⟨ta,tb⟩
  have sub : A.image (fun x => x+t) ⊆ A := by
    intro z hz
    obtain ⟨x,xa,rfl⟩ := mem_image.mp hz
    by_cases eq : x = 0
    · rwa [eq,zero_add]
    exact closed x xa eq t tb
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)])
  obtain ⟨x,xa,xt⟩ := mem_image.mp (show 0 ∈ A.image (fun x => x+t) by rwa [eq])
  exact unique x xa t tb xt

theorem scherk (a : 0 ∈ A) (b : 0 ∈ B)
    (add : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ C)
    (unique : ∀ x ∈ A, ∀ y ∈ B, x+y = 0 → y = 0) :
    A.card + B.card ≤ C.card + 1 := by
  induction e : B.card using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    by_cases closed : ∀ x ∈ A, x ≠ 0 → ∀ y ∈ B, x+y ∈ A
    · have sub : A ∪ B ⊆ C := by
        intro z hz
        rcases mem_union.mp hz with za|zb
        · simpa using add z za 0 b
        simpa using add 0 a z zb
      have eq := card_union_add_card_inter A B
      rw [intersection a b unique closed,card_singleton] at eq
      have := card_le_card sub
      omega
    push Not at closed
    obtain ⟨u,ua,ne,v,vb,miss⟩ := closed
    let D := B.filter fun y => u+y ∈ A
    let E := B.filter fun y => u+y ∉ A
    let T := E.image fun y => u+y
    have dis : Disjoint A T := by
      apply disjoint_left.mpr
      intro z za zt
      obtain ⟨y,hy,rfl⟩ := mem_image.mp zt
      exact (mem_filter.mp hy).2 za
    have small : D.card < n := by
      have part : D ⊆ B := filter_subset _ _
      have out : ¬B ⊆ D := fun inc => miss (mem_filter.mp (inc vb)).2
      exact (card_lt_card (show D ⊂ B from ⟨part,out⟩)).trans_eq e
    have db : 0 ∈ D := mem_filter.mpr ⟨b,by rwa [add_zero]⟩
    have incl (x : Q) (hx : x ∈ A ∪ T) (y : Q) (hy : y ∈ D) : x+y ∈ C := by
      obtain ⟨yb,uy⟩ := mem_filter.mp hy
      rcases mem_union.mp hx with xa|xt
      · exact add x xa y yb
      obtain ⟨z,zt,rfl⟩ := mem_image.mp xt
      rw [add_right_comm]
      exact add _ uy z (mem_filter.mp zt).1
    have one (x : Q) (hx : x ∈ A ∪ T) (y : Q) (hy : y ∈ D) (eq : x+y = 0) : y = 0 := by
      obtain ⟨yb,uy⟩ := mem_filter.mp hy
      rcases mem_union.mp hx with xa|xt
      · exact unique x xa y yb eq
      obtain ⟨z,zt,rfl⟩ := mem_image.mp xt
      rw [add_right_comm] at eq
      have zero := unique _ uy z (mem_filter.mp zt).1 eq
      exact ((mem_filter.mp zt).2 (by rwa [zero,add_zero])).elim
    have bound := ih D.card small (mem_union_left T a) db incl one rfl
    have num : D.card + E.card = B.card := card_filter_add_card_filter_not (s := B) _
    have size : T.card = E.card := card_image_of_injective _ (fun _ _ h => add_left_cancel h)
    rw [card_union_of_disjoint dis,size] at bound
    omega

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {ι Q : Type} {s t : Finset ι} {f : ι → Q} {k : ℕ}

def rowCount (s : Finset ι) (f : ι → Q) (z : Q) : ℕ :=
  (s.filter fun i => f i = z).card

theorem representatives (s : Finset ι) (f : ι → Q) :
    ∃ t ⊆ s, t.image f = s.image f ∧ t.card = (s.image f).card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨t,ts,eq,size⟩ := ih
    by_cases old : f i ∈ s.image f
    · exact ⟨t,ts.trans (subset_insert _ _),by rw [image_insert,insert_eq_of_mem old,eq],
        by rw [image_insert,insert_eq_of_mem old,size]⟩
    have out : i ∉ t := fun h => old (mem_image_of_mem _ (ts h))
    exact ⟨insert i t,insert_subset_insert _ ts,by rw [image_insert,image_insert,eq],
      by rw [image_insert,card_insert_of_notMem old,card_insert_of_notMem out,size]⟩

theorem remove_row (ts : t ⊆ s) (eq : t.image f = s.image f)
    (many : ∀ z, rowCount s f z ≤ k+1) : ∀ z, rowCount (s \ t) f z ≤ k := by
  intro z
  let U := (s \ t).filter fun i => f i = z
  let V := s.filter fun i => f i = z
  change U.card ≤ k
  rcases U.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨ij,iz⟩ := mem_filter.mp hi
  have hit : z ∈ t.image f := by
    rw [eq]
    exact mem_image.mpr ⟨i,(mem_sdiff.mp ij).1,iz⟩
  obtain ⟨j,jt,jz⟩ := mem_image.mp hit
  have sub : insert j U ⊆ V := by
    refine insert_subset (mem_filter.mpr ⟨ts jt,jz⟩) ?_
    exact filter_subset_filter _ sdiff_subset
  have num := card_le_card sub
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 jt)] at num
  change U.card+1 ≤ V.card at num
  have cap : V.card ≤ k+1 := many z
  omega

theorem peel (many : ∀ z, rowCount s f z ≤ 2*(k+1)) :
    ∃ r ⊆ s, ∃ t ⊆ s, Disjoint r t ∧ t.image f = s.image f ∧
      s.card ≤ r.card + 2*(s.image f).card ∧ ∀ z, rowCount r f z ≤ 2*k := by
  obtain ⟨t,ts,eq,size⟩ := representatives s f
  obtain ⟨u,us,val,num⟩ := representatives (s \ t) f
  have first := remove_row (k := 2*k+1) ts eq (fun z => by have := many z; omega)
  have second := remove_row (k := 2*k) us val first
  refine ⟨(s \ t) \ u,sdiff_subset.trans sdiff_subset,t,ts,
    disjoint_of_subset_left sdiff_subset sdiff_disjoint,eq,?_,second⟩
  have small := card_le_card (image_subset_image (f := f) (show s \ t ⊆ s from sdiff_subset))
  have := card_le_card ts
  rw [card_sdiff_of_subset us,card_sdiff_of_subset ts]
  omega

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {ι Q : Type} [AddCommGroup Q] {s r t : Finset ι} {f : ι → Q} {k : ℕ}

def reach (s : Finset ι) (f : ι → Q) (k : ℕ) : Finset Q :=
  (s.powerset.filter (fun u => u.card ≤ k)).image fun u => ∑ i ∈ u, f i

def Clean (s : Finset ι) (f : ι → Q) (k : ℕ) : Prop :=
  ∀ u ⊆ s, u.Nonempty → u.card ≤ k → (∑ i ∈ u, f i) ≠ 0

theorem hit {x : Q} :
    x ∈ reach s f k ↔ ∃ u ⊆ s, u.card ≤ k ∧ (∑ i ∈ u, f i) = x := by
  simp only [reach,mem_image,mem_filter,mem_powerset,and_assoc]

theorem origin (s : Finset ι) (f : ι → Q) (k : ℕ) : 0 ∈ reach s f k :=
  hit.mpr ⟨∅,empty_subset _,by simp,by simp⟩

theorem grow (free : Clean s f (k+1)) (rs : r ⊆ s) (ts : t ⊆ s) (dis : Disjoint r t) :
    (reach r f k).card + (t.image f).card ≤ (reach s f (k+1)).card := by
  have plus (x : Q) (hx : x ∈ reach r f k) (y : Q) (hy : y ∈ insert 0 (t.image f)) :
      x+y ∈ reach s f (k+1) := by
    obtain ⟨u,ur,uk,eq⟩ := hit.mp hx
    rcases mem_insert.mp hy with e|e
    · rw [e,add_zero]
      exact hit.mpr ⟨u,ur.trans rs,by omega,eq⟩
    obtain ⟨i,it,rfl⟩ := mem_image.mp e
    have out : i ∉ u := fun h => disjoint_left.mp dis (ur h) it
    exact hit.mpr ⟨insert i u,insert_subset (ts it) (ur.trans rs),
      by rw [card_insert_of_notMem out]; omega,by rw [sum_insert out,eq,add_comm]⟩
  have unique (x : Q) (hx : x ∈ reach r f k) (y : Q) (hy : y ∈ insert 0 (t.image f))
      (z : x+y = 0) : y = 0 := by
    rcases mem_insert.mp hy with e|e
    · exact e
    obtain ⟨i,it,rfl⟩ := mem_image.mp e
    obtain ⟨u,ur,uk,eq⟩ := hit.mp hx
    have out : i ∉ u := fun h => disjoint_left.mp dis (ur h) it
    exact (free (insert i u) (insert_subset (ts it) (ur.trans rs)) (insert_nonempty ..)
      (by rw [card_insert_of_notMem out]; omega) (by rw [sum_insert out,eq,add_comm,z])).elim
  have no : (0:Q) ∉ t.image f := by
    intro e
    obtain ⟨i,it,eq⟩ := mem_image.mp e
    exact free {i} (singleton_subset_iff.mpr (ts it)) (singleton_nonempty _)
      (by rw [card_singleton]; omega) (by rw [sum_singleton,eq])
  have bound := scherk (origin r f k) (mem_insert_self ..) plus unique
  rw [card_insert_of_notMem no] at bound
  omega

theorem half (free : Clean s f k) (few : ∀ z, rowCount s f z ≤ 2*k) :
    s.card + 2 ≤ 2*(reach s f k).card := by
  induction k generalizing s with
  | zero =>
    have empty : s = ∅ := by
      by_contra bad
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr bad
      have pos : 0 < rowCount s f (f i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      have := few (f i)
      omega
    have := card_pos.mpr (show (reach s f 0).Nonempty from ⟨0,origin ..⟩)
    rw [empty,card_empty]
    rw [empty] at this
    omega
  | succ k ih =>
    obtain ⟨r,rs,t,ts,dis,eq,size,smaller⟩ := peel few
    have old := ih (s := r) (fun u ur ne n => free u (ur.trans rs) ne (by omega)) smaller
    have step := grow free rs ts dis
    rw [eq] at step
    omega

theorem short_sum [Fintype Q] (few : ∀ z, rowCount s f z ≤ 2*k)
    (large : 2*Fintype.card Q < s.card+2) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ k ∧ (∑ i ∈ t, f i) = 0 := by
  by_contra! bad
  have free : Clean s f k := bad
  have := half free few
  have := card_le_univ (reach s f k)
  omega

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

open PacketSum

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {w : G →+ ℤ} {f : ι → G} {π : G →+ Q} {g : G}
variable {s t u : Finset ι} {c p : ℤ} {d : ℕ}

structure Longest (f : ι → G) (s t : Finset ι) (g : G) (c : ℤ) : Prop
    extends Span f t g c where
  sub : t ⊆ s
  best : ∀ v ⊆ s, ∀ j, Span f v g j → j ≤ c

theorem longest (f : ι → G) (s : Finset ι) (a : Axis w g π) :
    ∃ t, ∃ c, Longest f s t g c := by
  let F := s.powerset.filter fun u => ∃ k, Span f u g k
  have mem (u : Finset ι) : u ∈ F ↔ u ⊆ s ∧ ∃ k, Span f u g k := by
    simp only [F,mem_filter,mem_powerset]
  have empty : ∅ ∈ F := (mem _).mpr ⟨empty_subset _,_,Span.uniform (by simp)⟩
  obtain ⟨t,ht,best⟩ := exists_max_image F (fun u => ∑ i ∈ u, w (f i)) ⟨_,empty⟩
  obtain ⟨sub,c,e⟩ := (mem t).mp ht
  refine ⟨t,c,e,sub,?_⟩
  intro v vs j h
  have le := best v ((mem v).mpr ⟨vs,j,h⟩)
  rw [h.weight w,e.weight w] at le
  exact (mul_le_mul_iff_left₀ a.pos).mp le

theorem Longest.blocked (h : Longest f s t g c) (a : Axis w g π)
    (pos : ∀ i ∈ s, 0 < w (f i)) (sub : u ⊆ s \ t) (ne : u.Nonempty)
    (z : (∑ i ∈ u, π (f i)) = 0) : (c+1)*w g < ∑ i ∈ u, w (f i) := by
  by_contra! hi
  have lo := sum_pos (s := u) (fun i hi => pos _ (mem_sdiff.mp (sub hi)).1) ne
  obtain ⟨k,e,lower,upper⟩ := a.coeff z lo hi
  have dis := disjoint_of_subset_right sub disjoint_sdiff
  have better := h.best _ (union_subset h.sub (sub.trans sdiff_subset)) _
    (h.toSpan.extend dis e lower upper)
  omega

theorem Longest.free (h : Longest f s t g c) (a : Axis w g π)
    (good : Cap Q d) (hp : 0 < p) (pos : ∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p)
    (wide : (d:ℤ)*p ≤ (c+1)*w g) : Avoids (fun i => π (f i)) (s \ t) := by
  intro u sub live z
  obtain ⟨i,hi⟩ := live
  obtain ⟨v,vu,_,atom⟩ := marked z hi
  have high := h.blocked a (fun j hj => (pos j hj).1) (vu.trans sub) atom.nonempty atom.zero
  have tiny : (v.card:ℤ) ≤ d := by exact_mod_cast good ι v _ atom
  have small := sum_le_sum (s := v) (fun j hj => (pos _ (mem_sdiff.mp (sub (vu hj))).1).2)
  rw [sum_const,nsmul_eq_mul] at small
  exact (lt_irrefl _ (high.trans_le (small.trans ((mul_le_mul_of_nonneg_right tiny hp.le).trans wide))))

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {w : G →+ ℤ} {f : ι → G} {π : G →+ Q} {g : G}
variable {s U r E t : Finset ι} {c u : ℤ}

def Band (w : G →+ ℤ) (f : ι → G) (U : Finset ι) (u : ℤ) : Prop :=
  ∀ i ∈ U, u < 2*w (f i) ∧ w (f i) ≤ u

def Popular (f : ι → G) (U : Finset ι) (g : G) : Prop :=
  (∃ i ∈ U, f i = g) ∧ ∀ i ∈ U, rowCount U f (f i) ≤ rowCount U f g

omit [AddCommGroup G] in
theorem popular (f : ι → G) (ne : U.Nonempty) : ∃ g, Popular f U g := by
  obtain ⟨i,hi,best⟩ := exists_max_image U (fun j => rowCount U f (f j)) ne
  exact ⟨f i,⟨i,hi,rfl⟩,best⟩

theorem Band.unique (band : Band w f U u) (high : u < 2*w g) (a : Axis w g π)
    {i j : ι} (hi : i ∈ U) (hj : j ∈ U) (eq : π (f i) = π (f j)) : f i = f j := by
  obtain ⟨k,e⟩ := (a.kernel (f i-f j)).mp (by rw [map_sub,eq,sub_self])
  have value := congrArg w e
  rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id] at value
  obtain ⟨il,ir⟩ := band i hi
  obtain ⟨jl,jr⟩ := band j hj
  have low : -1 < k := (mul_lt_mul_iff_left₀ a.pos).mp (by rw [neg_one_mul,← value]; omega)
  have top : k < 1 := (mul_lt_mul_iff_left₀ a.pos).mp (by rw [one_mul,← value]; omega)
  rw [show k = 0 by omega,zero_smul] at e
  exact sub_eq_zero.mp e

theorem Popular.frequency (h : Popular f U g) (band : Band w f U u) (a : Axis w g π)
    (sub : r ⊆ U) : ∀ z, rowCount r (fun i => π (f i)) z ≤ rowCount U f g := by
  obtain ⟨j,hj,eg⟩ := h.1
  have high : u < 2*w g := eg ▸ (band j hj).1
  intro z
  let R := r.filter fun i => π (f i) = z
  change R.card ≤ _
  rcases R.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨ir,iz⟩ := mem_filter.mp hi
  apply le_trans _ (h.2 i (sub ir))
  apply card_le_card
  intro k hk
  obtain ⟨kr,kz⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨sub kr,band.unique high a (sub kr) (sub ir) (kz.trans iz.symm)⟩

theorem Longest.seed (h : Longest f (s \ E) t g c) (a : Axis w g π) (sub : U ⊆ s)
    (out : ∀ i ∈ E, π (f i) ≠ 0) : (rowCount U f g:ℤ) ≤ c := by
  let M := U.filter fun i => f i = g
  have inside : M ⊆ s \ E := by
    intro i hi
    obtain ⟨iu,eq⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨sub iu,fun bad => out i bad (by rw [eq,a.vanish])⟩
  exact h.best _ inside _ (Span.uniform (fun _ hi => (mem_filter.mp hi).2))

theorem Longest.band_rest [Fintype Q] (h : Longest f (s \ E) t g c)
    (a : Axis w g π) (sub : U ⊆ s) (pos : ∀ i ∈ s, 0 < w (f i))
    (band : Band w f U u) (freq : Popular f U g) (out : ∀ i ∈ E, π (f i) ≠ 0) :
    ((U \ E) \ t).card + 2 ≤ 2*Fintype.card Q := by
  let k := (rowCount U f g+1)/2
  let R := (U \ E) \ t
  have ru : R ⊆ U := sdiff_subset.trans sdiff_subset
  have few (z : Q) : rowCount R (fun i => π (f i)) z ≤ 2*k := by
    have upper := freq.frequency band a ru z
    dsimp only [k]
    omega
  by_contra! large
  obtain ⟨v,vr,live,small,z⟩ := short_sum few large
  have inside : v ⊆ (s \ E) \ t := vr.trans (sdiff_subset_sdiff (sdiff_subset_sdiff sub
    Subset.rfl) Subset.rfl)
  have big := h.blocked a (fun i hi => pos i (mem_sdiff.mp hi).1) inside live z
  have raw := sum_le_sum (s := v) (fun i hi => (band i (ru (vr hi))).2)
  rw [sum_const,nsmul_eq_mul] at raw
  obtain ⟨i,hi,e⟩ := freq.1
  have high : u < 2*w g := e ▸ (band i hi).1
  have count := h.seed a sub out
  have mult : (v.card:ℤ)*2 ≤ c+1 := by
    dsimp only [k] at small
    omega
  have less := mul_le_mul_of_nonneg_right mult a.pos.le
  have le := mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg (α := ℤ) v.card)
  linarith only [big,raw,less,le]

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {ι G : Type} [AddCommGroup G]
variable {s b r u : Finset ι} {F : ι → Finset ι}

structure Layout (s b : Finset ι) (F : ι → Finset ι) : Prop where
  cover : b.biUnion F = s
  separate : (b : Set ι).PairwiseDisjoint F
  keep : ∀ i ∈ b, i ∈ F i

theorem Layout.sub (h : Layout s b F) (ub : u ⊆ b) : u.biUnion F ⊆ s := by
  rw [← h.cover]
  exact biUnion_subset_biUnion_of_subset_left F ub

theorem Layout.live (h : Layout s b F) (ub : u ⊆ b) (ne : u.Nonempty) :
    (u.biUnion F).Nonempty := by
  obtain ⟨i,hi⟩ := ne
  exact ⟨i,mem_biUnion.mpr ⟨i,hi,h.keep i (ub hi)⟩⟩

theorem Layout.miss (h : Layout s b F) (ub : u ⊆ b) (ne : u ≠ b) :
    ¬s ⊆ u.biUnion F := by
  intro all
  apply ne
  refine Subset.antisymm ub ?_
  intro i ib
  have mem : i ∈ s := by rw [← h.cover]; exact mem_biUnion.mpr ⟨i,ib,h.keep i ib⟩
  obtain ⟨j,ju,ij⟩ := mem_biUnion.mp (all mem)
  by_cases eq : i = j
  · exact eq.symm ▸ ju
  exact (disjoint_left.mp (h.separate ib (ub ju) eq) (h.keep i ib) ij).elim

theorem Layout.value (h : Layout s b F) (ub : u ⊆ b) (f : ι → G) :
    ∑ j ∈ u.biUnion F, f j = ∑ i ∈ u, ∑ j ∈ F i, f j :=
  sum_biUnion (fun _ hi _ hj => h.separate (ub hi) (ub hj))

theorem Layout.full (h : Layout s b F) (f : ι → G) :
    ∑ i ∈ b, ∑ j ∈ F i, f j = ∑ j ∈ s, f j := by
  rw [← h.value Subset.rfl,h.cover]

theorem allocate (dis : Disjoint r b) (c : ι → ℕ) (enough : r.card ≤ ∑ i ∈ b, c i) :
    ∃ F : ι → Finset ι, Layout (r ∪ b) b F ∧
      ∀ i ∈ b, (F i).erase i ⊆ r ∧ ((F i).erase i).card ≤ c i := by
  induction b using Finset.induction_on generalizing r with
  | empty =>
    have e : r = ∅ := card_eq_zero.mp (by simpa using enough)
    exact ⟨fun _ => ∅,⟨by simp [e],by simp,by simp⟩,by simp⟩
  | @insert i b ib ih =>
    rw [sum_insert ib] at enough
    obtain ⟨t,tr,size⟩ := exists_subset_card_eq (min_le_left r.card (c i))
    have split := disjoint_insert_right.mp dis
    have rest : (r \ t).card ≤ ∑ j ∈ b, c j := by
      rw [card_sdiff_of_subset tr]
      omega
    obtain ⟨A,h,small⟩ := ih (disjoint_of_subset_left sdiff_subset split.2) rest
    let F : ι → Finset ι := fun j => if j = i then insert i t else A j
    have fi : F i = insert i t := by simp [F]
    have old (j : ι) (jb : j ∈ b) : F j = A j := by
      simp [F,show j ≠ i from fun eq => ib (eq ▸ jb)]
    have away (j : ι) (jb : j ∈ b) : Disjoint (insert i t) (A j) := by
      have sub : A j ⊆ (r \ t) ∪ b := by
        rw [← h.cover]
        exact subset_biUnion_of_mem _ jb
      apply disjoint_of_subset_right sub
      refine disjoint_insert_left.mpr ⟨?_,disjoint_union_right.mpr ⟨disjoint_sdiff,?_⟩⟩
      · intro hi
        exact (mem_union.mp hi).elim (fun hr => split.1 (mem_sdiff.mp hr).1) ib
      exact disjoint_of_subset_left tr split.2
    refine ⟨F,⟨?_,?_,?_⟩,?_⟩
    · rw [biUnion_insert,fi,biUnion_congr rfl old,h.cover]
      ext j
      simp only [mem_union,mem_insert,mem_sdiff]
      have ht : j ∈ t → j ∈ r := fun z => tr z
      grind
    · intro j hj k hk ne
      change Disjoint (F j) (F k)
      rcases mem_insert.mp hj with rfl|jb <;> rcases mem_insert.mp hk with rfl|kb
      · exact (ne rfl).elim
      · rw [fi,old _ kb]
        exact away _ kb
      · rw [old _ jb,fi]
        exact (away _ jb).symm
      rw [old _ jb,old _ kb]
      exact h.separate jb kb ne
    · intro j hj
      rcases mem_insert.mp hj with rfl|jb
      · rw [fi]; exact mem_insert_self ..
      rw [old _ jb]
      exact h.keep _ jb
    intro j hj
    rcases mem_insert.mp hj with rfl|jb
    · rw [fi,erase_insert (fun hit => split.1 (tr hit))]
      exact ⟨tr,by omega⟩
    rw [old _ jb]
    exact ⟨(small j jb).1.trans sdiff_subset,(small j jb).2⟩

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {ι : Type} {r b : Finset ι} {x : ι → ℤ} {p k : ℤ} {d : ℕ}

theorem room (hp : 0 < p) (neg : ∀ i ∈ b, x i ≤ -k)
    (high : p*(d-2:ℤ)+(p+k-1)*b.card < -(∑ i ∈ b, x i)) :
    d ≤ (∑ i ∈ b, ((-x i-k)/p).toNat)+1 := by
  let A : ι → ℕ := fun i => ((-x i-k)/p).toNat
  have each (i : ι) (hi : i ∈ b) : -x i ≤ p*(A i:ℤ)+(p+k-1) := by
    have ok := Int.ediv_nonneg (show 0 ≤ -x i-k by have := neg i hi; omega) hp.le
    have eq := Int.emod_add_mul_ediv (-x i-k) p
    have lt := Int.emod_lt_of_pos (-x i-k) hp
    dsimp only [A]
    rw [Int.toNat_of_nonneg ok]
    omega
  have bound := sum_le_sum each
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm (b.card:ℤ),
      ← Nat.cast_sum] at bound
  have lt := (mul_lt_mul_iff_right₀ hp).mp (lt_of_add_lt_add_right (high.trans_le bound))
  change d ≤ (∑ i ∈ b, A i)+1
  omega

theorem fill_groups (dis : Disjoint r b) (hp : 0 < p) (small : r.card < d)
    (pos : ∀ i ∈ r, x i ≤ p) (neg : ∀ i ∈ b, x i ≤ -k)
    (high : p*(d-2:ℤ)+(p+k-1)*b.card < -(∑ i ∈ b, x i)) :
    ∃ F : ι → Finset ι, Layout (r ∪ b) b F ∧ ∀ i ∈ b, (∑ j ∈ F i, x j) ≤ -k := by
  have enough := room hp neg high
  obtain ⟨F,q,fit⟩ := allocate dis (fun i => ((-x i-k)/p).toNat) (by omega)
  refine ⟨F,q,?_⟩
  intro i ib
  obtain ⟨sub,sz⟩ := fit i ib
  have lim := neg i ib
  have ok := Int.ediv_nonneg (show 0 ≤ -x i-k by omega) hp.le
  have count : (((F i).erase i).card:ℤ) ≤ (-x i-k)/p := by omega
  have total := (mul_le_mul_of_nonneg_right count hp.le).trans (Int.ediv_mul_le _ hp.ne')
  have e := sum_le_sum (s := (F i).erase i) (fun j hj => pos _ (sub hj))
  rw [sum_const,nsmul_eq_mul] at e
  have eq := sum_erase_add _ x (q.keep i ib)
  omega

theorem ordered_rest {F : ι → Finset ι} {s u : Finset ι} (q : Layout s b F)
    (neg : ∀ i ∈ b, (∑ j ∈ F i, x j) ≤ -k) (hk : 0 < k)
    (sub : u ⊆ b) (live : u.Nonempty) : (∑ j ∈ u.biUnion F, x j) ≤ -k := by
  rw [q.value sub]
  have z := sum_le_sum (s := u) (fun i hi => neg i (sub hi))
  rw [sum_const,nsmul_eq_mul] at z
  exact z.trans (by
    have big := mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ u.card by
      have := card_pos.mpr live
      omega) (show -k ≤ 0 by omega)
    rwa [one_mul] at big)

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

open PacketSum

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {w : G →+ ℤ} {f : ι → G} {π : G →+ Q} {g : G}
variable {s t r b u : Finset ι} {c k : ℤ} {F : ι → Finset ι} {d : ℕ}

theorem cut (atom : Atom f s) (a : Axis w g π) (sub : t ⊆ s) (h : Span f t g c)
    (out : r ⊆ s \ t) (q : Layout r b F)
    (neg : ∀ i ∈ b, (∑ j ∈ F i, w (f j)) ≤ -k) (hk : 0 < k)
    (gap : -(c*w g)-k ≤ ∑ j ∈ r, w (f j))
    (ub : u ⊆ b) (live : u.Nonempty)
    (z : (∑ i ∈ u, ∑ j ∈ F i, π (f j)) = 0) : u = b := by
  by_contra ne
  have less := ordered_rest q neg hk ub live
  have rest := ordered_rest q neg hk (show b \ u ⊆ b from sdiff_subset)
    (sdiff_nonempty.mpr (fun bad => ne (Subset.antisymm ub bad)))
  have add := sum_sdiff (f := fun i => ∑ j ∈ F i, w (f j)) ub
  rw [← q.value ub,← q.value sdiff_subset,q.full] at add
  apply h.forbid a atom sub ((q.sub ub).trans out)
  · exact fun e => q.miss ub ne (out.trans e)
  · rw [q.value ub]
    exact z
  · omega
  omega

theorem projected_bound (atom : Atom f s) (a : Axis w g π) (sub : t ⊆ s) (h : Span f t g c)
    (cap : Cap Q d) (q : Layout (s \ t) b F) (live : b.Nonempty)
    (neg : ∀ i ∈ b, (∑ j ∈ F i, w (f j)) ≤ -1) : b.card ≤ d := by
  have sum := sum_sdiff (f := f) sub
  rw [atom.zero,h.total] at sum
  have eq : (∑ i ∈ s \ t, f i) = -(c • g) := eq_neg_of_add_eq_zero_left sum
  refine cap ι b (fun i => ∑ j ∈ F i, π (f j)) ⟨live,?_,?_⟩
  · rw [q.full,← map_sum,eq,map_neg,map_zsmul,a.vanish,smul_zero,neg_zero]
  intro u ub ne z
  refine cut atom a sub h Subset.rfl q neg (by decide) ?_ ub ne z
  rw [← map_sum,eq,map_neg,map_zsmul,zsmul_eq_mul,Int.cast_id]
  omega

theorem projected_drop {v : ι} (atom : Atom f s) (a : Axis w g π) (sub : t ⊆ s)
    (h : Span f t g c) (cap : Cap Q d) (mem : v ∈ s \ t) (nz : π (f v) ≠ 0)
    (small : w (f v) ≤ k) (hk : 0 < k) (q : Layout ((s \ t).erase v) b F)
    (neg : ∀ i ∈ b, (∑ j ∈ F i, w (f j)) ≤ -k) : b.card < d := by
  have sum := sum_sdiff (f := f) sub
  rw [atom.zero,h.total,← sum_erase_add _ _ mem] at sum
  have eq : (∑ i ∈ (s \ t).erase v, f i) = -(c • g)-f v :=
    eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left sum)
  apply short cap (q := fun i => ∑ j ∈ F i, π (f j))
  intro u ub ne z
  have gap : -(c*w g)-k ≤ ∑ j ∈ (s \ t).erase v, w (f j) := by
    rw [← map_sum,eq,map_sub,map_neg,map_zsmul,zsmul_eq_mul,Int.cast_id]
    omega
  have full := cut atom a sub h (erase_subset _ _) q neg hk gap ub ne z
  rw [full,q.full,← map_sum,eq,map_sub,map_neg,map_zsmul,a.vanish,smul_zero,neg_zero,zero_sub,
    neg_eq_zero] at z
  exact nz z

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

open PacketSum

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {w : G →+ ℤ} {f : ι → G} {π : G →+ Q} {g : G}
variable {A B : Finset ι} {p : ℤ} {d : ℕ}

def Ready (f : ι → G) (A : Finset ι) (g : G) (π : G →+ Q) : Prop :=
  ∀ E ⊆ A, E.card ≤ 1 → (∀ i ∈ E, π (f i) ≠ 0) →
    ∃ t ⊆ A \ E, ∃ c, Span f t g c ∧ Avoids (fun i => π (f i)) ((A \ E) \ t)

theorem Ready.none (h : Ready f A g π) :
    ∃ t ⊆ A, ∃ c, Span f t g c ∧ Avoids (fun i => π (f i)) (A \ t) := by
  simpa using h ∅ (empty_subset _) (by simp) (by simp)

theorem Ready.bound (h : Ready f A g π) (atom : Atom f (A ∪ B)) (a : Axis w g π)
    (cap : Cap Q d) (dis : Disjoint A B) (ne : B.Nonempty)
    (hp : 0 < p) (pos : ∀ i ∈ A, w (f i) ≤ p) (neg : ∀ i ∈ B, w (f i) ≤ -1)
    (high : p*(d-2:ℤ)+p*B.card < -(∑ i ∈ B, w (f i))) : B.card ≤ d := by
  obtain ⟨t,sub,c,span,free⟩ := h.none
  obtain ⟨F,q,small⟩ := fill_groups (disjoint_of_subset_left sdiff_subset dis) hp
    (short cap free) (fun _ hi => pos _ (mem_sdiff.mp hi).1) neg (by simpa using high)
  have eq : (A \ t) ∪ B = (A ∪ B) \ t := by
    ext i
    have off : i ∈ t → i ∉ B := fun hi => disjoint_left.mp dis (sub hi)
    simp only [mem_union,mem_sdiff]
    grind
  rw [eq] at q
  exact projected_bound atom a (sub.trans subset_union_left) span cap q ne small

theorem Ready.vanish (h : Ready f A g π) (atom : Atom f (A ∪ B)) (a : Axis w g π)
    (cap : Cap Q d) (dis : Disjoint A B) (many : d ≤ B.card)
    (hp : 0 < p) (pos : ∀ i ∈ A, w (f i) ≤ p) (neg : ∀ i ∈ B, w (f i) ≤ -p)
    (high : p*(d-2:ℤ)+(p+p-1)*B.card < -(∑ i ∈ B, w (f i))) :
    ∀ i ∈ A, π (f i) = 0 := by
  intro v va
  by_contra nz
  obtain ⟨t,sub,c,span,free⟩ := h {v} (singleton_subset_iff.mpr va) (by simp) (by simpa using nz)
  have ta := sub.trans sdiff_subset
  have dis' : Disjoint ((A \ {v}) \ t) B := disjoint_of_subset_left (sdiff_subset.trans sdiff_subset) dis
  obtain ⟨F,q,small⟩ := fill_groups dis' hp (short cap free)
    (fun _ hi => pos _ (mem_sdiff.mp (mem_sdiff.mp hi).1).1) neg high
  have eq : (A \ {v}) \ t ∪ B = ((A ∪ B) \ t).erase v := by
    ext i
    have off : i ∈ t → i ∉ B := fun hi => disjoint_left.mp dis (ta hi)
    have nv : v ∉ B := disjoint_left.mp dis va
    simp only [mem_union,mem_erase,mem_sdiff,mem_singleton]
    grind
  rw [eq] at q
  have outside : v ∈ (A ∪ B) \ t := mem_sdiff.mpr
    ⟨mem_union_left _ va,fun hit => (mem_sdiff.mp (sub hit)).2 (mem_singleton_self v)⟩
  exact many.not_gt (projected_drop atom a (ta.trans subset_union_left) span cap
    outside nz (pos _ va) hp q small)

theorem Ready.entire (h : Ready f A g π) (z : ∀ i ∈ A, π (f i) = 0) :
    ∃ c, Span f A g c := by
  obtain ⟨t,sub,c,e,free⟩ := h.none
  have all : A ⊆ t := by
    intro i hi
    by_contra no
    exact free {i} (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,no⟩))
      (singleton_nonempty _) (by rw [sum_singleton,z i hi])
  exact ⟨c,Subset.antisymm sub all ▸ e⟩

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

open PacketSum

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H] {s t : Finset ι}
variable {p : ι → G} {q : ι → H}

theorem PacketSum.Avoids.append (sub : t ⊆ s) (old : Avoids p (s \ t)) (extra : Atom q t)
    (off : ∀ i ∈ s, i ∉ t → q i = 0) (balance : ∑ i ∈ s, p i = 0) :
    Atom (fun i => (p i,q i)) s := by
  have select (u : Finset ι) (us : u ⊆ s) :
      (∑ i ∈ t ∩ u, q i) = ∑ i ∈ u, q i := by
    refine sum_subset inter_subset_right (fun i hi miss => off _ (us hi) ?_)
    exact fun h => miss (mem_inter.mpr ⟨h,hi⟩)
  have no (u : Finset ι) (us : u ⊆ s) (live : u.Nonempty) (z : (∑ i ∈ u, p i) = 0) :
      (t ∩ u).Nonempty := by
    by_contra h
    have side : u ⊆ s \ t := fun i hi => mem_sdiff.mpr
      ⟨us hi,fun ht => h ⟨i,mem_inter.mpr ⟨ht,hi⟩⟩⟩
    exact old _ side live z
  refine ⟨extra.nonempty.mono sub,(pair_zero _ _ _).mpr ⟨balance,?_⟩,?_⟩
  · rw [← select s Subset.rfl,inter_eq_left.mpr sub,extra.zero]
  intro u us live zero
  obtain ⟨z,w⟩ := (pair_zero _ _ _).mp zero
  have all := extra.least _ inter_subset_left (no u us live z) ((select u us).trans w)
  refine Subset.antisymm us ?_
  by_contra miss
  obtain ⟨i,hi⟩ := no (s \ u) sdiff_subset (sdiff_nonempty.mpr miss)
    (remove_zero us balance z)
  obtain ⟨it,rest⟩ := mem_inter.mp hi
  exact (mem_sdiff.mp rest).2 (mem_inter.mp (show i ∈ t ∩ u by rwa [all])).2

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι G : Type*} [AddCommGroup G] {s : Finset ι} {F : ι → Finset ι}

structure Before (s : Finset ι) (F : ι → Finset ι) : Prop where
  sub : ∀ i ∈ s, F i ⊆ s
  miss : ∀ i ∈ s, i ∉ F i
  chain : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → insert i (F i) ⊆ F j ∨ insert j (F j) ⊆ F i

theorem before_exists (s : Finset ι) : ∃ F, Before s F := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by constructor <;> simp⟩
  | @insert a s ha ih =>
    obtain ⟨F,q⟩ := ih
    have d : ∀ i ∈ s, i ≠ a := fun i hi e => ha (e ▸ hi)
    refine ⟨fun i => if i = a then s else F i,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · simp
      · rw [ite_eq_right (d i h)]
        exact (q.sub i h).trans (subset_insert _ _)
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · simpa using ha
      · rw [ite_eq_right (d i h)]
        exact q.miss i h
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|k
      · exact (e rfl).elim
      · right
        rw [ite_eq_right (d j k),ite_eq_left rfl]
        exact insert_subset k (q.sub j k)
      · left
        rw [ite_eq_right (d i h),ite_eq_left rfl]
        exact insert_subset h (q.sub i h)
      · rw [ite_eq_right (d i h),ite_eq_right (d j k)]
        exact q.chain i h j k e

theorem Before.cycle (q : Before s F) (p : ι → G) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ t ⊆ s, j ∉ t ∧ (i = j ∧ t = ∅ ∨ i ∈ t) ∧
      ∃ k : ℤ, (∑ a ∈ t, p a) = (∑ a ∈ F j, p a) - (∑ a ∈ F i, p a) +
        k • (∑ a ∈ s, p a) := by
  by_cases d : i = j
  · exact ⟨∅,empty_subset _,notMem_empty _,Or.inl ⟨d,rfl⟩,0,by simp [d]⟩
  rcases q.chain i hi j hj d with f|f
  · have sub := (subset_insert _ _).trans f
    refine ⟨F j \ F i,sdiff_subset.trans (q.sub j hj),
      fun h => q.miss _ hj (mem_sdiff.mp h).1,
      Or.inr (mem_sdiff.mpr ⟨f (mem_insert_self _ _),q.miss _ hi⟩),0,?_⟩
    rw [zero_zsmul,add_zero,eq_sub_iff_add_eq]
    exact sum_sdiff sub
  · have sub := (subset_insert _ _).trans f
    have sj : j ∈ F i \ F j := mem_sdiff.mpr ⟨f (mem_insert_self _ _),q.miss _ hj⟩
    have si : i ∉ F i \ F j := fun h => q.miss _ hi (mem_sdiff.mp h).1
    refine ⟨s \ (F i \ F j),sdiff_subset,fun h => (mem_sdiff.mp h).2 sj,
      Or.inr (mem_sdiff.mpr ⟨hi,si⟩),1,?_⟩
    rw [one_zsmul,← sum_sdiff (f := p) (sdiff_subset.trans (q.sub i hi) : F i \ F j ⊆ s),
      ← sum_sdiff (f := p) sub]
    abel

theorem Before.distinct (q : Before s F) {p : ι → G} (h : Atom p s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ t ⊆ s, (∑ a ∈ t, p a) = (∑ a ∈ F j, p a) - (∑ a ∈ F i, p a) ∧
      ((∑ a ∈ t, p a) = 0 → i = j) := by
  obtain ⟨t,sub,miss,atI,k,e⟩ := q.cycle p hi hj
  rw [h.zero,zsmul_zero,add_zero] at e
  refine ⟨t,sub,e,fun z => ?_⟩
  rcases atI with a|a
  · exact a.1
  · exact (miss ((h.least _ sub ⟨i,a⟩ z).symm ▸ hj)).elim

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t : Finset ι} {p : ι → ℤ × H}
variable {A B : Finset ι}

theorem fst_sum (s : Finset ι) (p : ι → ℤ × H) :
    (∑ i ∈ s, p i).1 = ∑ i ∈ s, (p i).1 :=
  congrArg Prod.fst (sum_pairs s (fun i => (p i).1) (fun i => (p i).2))

theorem fst_times (k : ℤ) (v : ℤ × H) : (k • v).1 = k*v.1 := by
  change k • v.1 = _
  rw [zsmul_eq_mul,Int.cast_id]

structure Cut (s A B : Finset ι) : Prop where
  cover : A ∪ B = s
  sep : Disjoint A B

theorem cut_exists (s : Finset ι) (f : ι → ℤ) :
    ∃ A B, Cut s A B ∧ (∀ i ∈ A, 0 ≤ f i) ∧ (∀ i ∈ B, f i < 0) := by
  refine ⟨s.filter (fun i => 0 ≤ f i),s.filter (fun i => f i < 0),⟨?_,?_⟩,
    fun _ h => (mem_filter.mp h).2,fun _ h => (mem_filter.mp h).2⟩
  · ext i
    simp only [mem_union,mem_filter]
    by_cases hi : i ∈ s <;> simp [hi]
    omega
  · exact disjoint_left.mpr fun i hi hj => ((mem_filter.mp hj).2.not_ge (mem_filter.mp hi).2)

theorem Cut.left (c : Cut s A B) : A ⊆ s := c.cover ▸ subset_union_left
theorem Cut.right (c : Cut s A B) : B ⊆ s := c.cover ▸ subset_union_right

theorem Cut.flip (c : Cut s A B) : Cut s B A := ⟨(union_comm ..).trans c.cover,c.sep.symm⟩

theorem Cut.parts {G : Type*} [AddCommGroup G] (c : Cut s A B) (f : ι → G) :
    (∑ i ∈ A, f i)+(∑ i ∈ B, f i) = ∑ i ∈ s, f i := by rw [← sum_union c.sep,c.cover]

theorem Cut.signs (c : Cut s A B) {f : ι → ℤ} (zero : (∑ i ∈ s, f i) = 0)
    (live : ∃ i ∈ s, f i ≠ 0) (pos : ∀ i ∈ A, 0 ≤ f i) (neg : ∀ i ∈ B, f i < 0) :
    0 < ∑ i ∈ A, f i := by
  obtain ⟨i,hi,d⟩ := live
  rw [← c.cover] at hi
  rcases mem_union.mp hi with h|h
  · exact sum_pos' pos ⟨i,h,lt_of_le_of_ne (pos i h) (Ne.symm d)⟩
  · have n := sum_neg neg ⟨i,h⟩
    have e := c.parts f
    omega

def Live (p : ι → ℤ × H) (s : Finset ι) := ∃ i ∈ s, (p i).1 ≠ 0

structure Layout (p : ι → ℤ × H) (s : Finset ι) where
  atom : Atom p s
  A : Finset ι
  B : Finset ι
  cut : Cut s A B
  pos : ∀ i ∈ A, 0 ≤ (p i).1
  neg : ∀ i ∈ B, (p i).1 < 0
  F : ι → Finset ι
  J : ι → Finset ι
  first : Before A F
  last : Before B J
  high : 0 < (∑ i ∈ A, p i).1

theorem layout_exists (a : Atom p s) (live : Live p s) : Nonempty (Layout p s) := by
  obtain ⟨A,B,c,x,y⟩ := cut_exists s (fun i => (p i).1)
  obtain ⟨F,l⟩ := before_exists A
  obtain ⟨J,r⟩ := before_exists B
  have z : (∑ i ∈ s, (p i).1) = 0 := by rw [← fst_sum,a.zero]; rfl
  exact ⟨⟨a,A,B,c,x,y,F,J,l,r,by rw [fst_sum]; exact c.signs z live x y⟩⟩

namespace Layout

variable (L : Layout p s)

def base := ∑ i ∈ L.A, p i
def total := L.base.1
def pairs := L.A ×ˢ L.B
def spot (v : ι × ι) := (∑ i ∈ L.F v.1, p i) - (∑ j ∈ L.J v.2, p j)

theorem positive : 0 < L.total := L.high

theorem balance : (∑ j ∈ L.B, p j) = -L.base :=
  eq_neg_of_add_eq_zero_left ((L.cut.flip.parts p).trans L.atom.zero)

theorem sum_A : (∑ i ∈ L.A, (p i).1) = L.total := (fst_sum _ _).symm

theorem sum_B : (∑ j ∈ L.B, (p j).1) = -L.total := by
  rw [← fst_sum,L.balance]; rfl

theorem limits {v : ι × ι} (h : v ∈ L.pairs) :
    0 ≤ (p v.1).1 ∧ (p v.2).1 < 0 ∧ (p v.1).1 ≤ L.total ∧ -L.total ≤ (p v.2).1 := by
  obtain ⟨a,b⟩ := mem_product.mp h
  refine ⟨L.pos _ a,L.neg _ b,(single_le_sum L.pos a).trans_eq L.sum_A,?_⟩
  have e := single_le_sum (f := fun i => -(p i).1)
    (fun i hi => neg_nonneg.mpr (L.neg i hi).le) b
  rw [sum_neg_distrib,L.sum_B] at e
  omega

end Layout

def span (p : ι → ℤ × H) (v : ι × ι) := (p v.1).1-(p v.2).1

theorem Layout.span_pos (L : Layout p s) {v : ι × ι} (h : v ∈ L.pairs) : 0 < span p v := by
  have := L.limits h
  unfold span
  omega

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t : Finset ι} {p : ι → ℤ × H}

def residue (U v : ℤ × H) := v - (v.1 / U.1) • U

theorem residue_range (U v : ℤ × H) (h : 0 < U.1) :
    (residue U v).1 ∈ Ico 0 U.1 := by
  have e : (residue U v).1 = v.1 % U.1 := by
    rw [residue,Prod.fst_sub,fst_times,mul_comm]
    have := Int.emod_add_mul_ediv v.1 U.1
    omega
  rw [e,mem_Ico]
  exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

theorem residue_diff {U a b z w : ℤ × H} (h : residue U (a+z) = residue U (b+w)) :
    ∃ k : ℤ, z-w = b-a+k • U := by
  unfold residue at h
  refine ⟨(a+z).1 / U.1 - (b+w).1 / U.1,?_⟩
  rw [sub_zsmul]
  calc
    _ = ((a+z) - ((a+z).1 / U.1) • U) - a - w + ((a+z).1 / U.1) • U := by abel
    _ = _ := by rw [h]; abel

namespace Layout

variable {L : Layout p s} {v w : ι × ι} {z z' : ℤ × H}

structure Arc (L : Layout p s) (v w : ι × ι) (y : ℤ × H) where
  I : Finset ι
  J : Finset ι
  left : I ⊆ L.A
  right : J ⊆ L.B
  omitA : w.1 ∉ I
  omitB : w.2 ∉ J
  startA : v.1 = w.1 ∧ I = ∅ ∨ v.1 ∈ I
  startB : v.2 = w.2 ∧ J = ∅ ∨ v.2 ∈ J
  k : ℤ
  form : y = (∑ i ∈ I, p i) - (∑ j ∈ J, p j) + k • L.base

theorem arcs (hv : v ∈ L.pairs) (hw : w ∈ L.pairs)
    (eq : residue L.base (L.spot v + z) = residue L.base (L.spot w + z')) :
    Nonempty (Arc L v w (z-z')) := by
  obtain ⟨a,b⟩ := mem_product.mp hv
  obtain ⟨c,d⟩ := mem_product.mp hw
  obtain ⟨I,l,i,f,m,x⟩ := L.first.cycle p a c
  obtain ⟨J,r,j,g,n,y⟩ := L.last.cycle p b d
  obtain ⟨k,e⟩ := residue_diff eq
  refine ⟨⟨I,J,l,r,i,j,f,g,k-m-n,?_⟩⟩
  rw [e,x,y,L.balance,zsmul_neg,sub_zsmul,sub_zsmul]
  unfold spot base
  abel

namespace Arc

variable {y : ℤ × H} (q : Arc L v w y)

def x := ∑ i ∈ q.I, (p i).1
def b := ∑ j ∈ q.J, (p j).1

theorem entry : y.1 = q.x - q.b + q.k * L.total := by
  have h := congrArg Prod.fst q.form
  rw [Prod.fst_add,Prod.fst_sub,fst_times,fst_sum,fst_sum] at h
  exact h

theorem range (hw : w ∈ L.pairs) :
    0 ≤ q.x ∧ q.x ≤ L.total ∧ -L.total < q.b ∧ q.b ≤ 0 := by
  have n : (L.B \ q.J).Nonempty :=
    ⟨w.2,mem_sdiff.mpr ⟨(mem_product.mp hw).2,q.omitB⟩⟩
  have e := sum_sdiff (f := fun i => (p i).1) q.right
  have h : (∑ i ∈ L.B \ q.J, (p i).1) < 0 :=
    sum_neg (fun i hi => L.neg i (mem_sdiff.mp hi).1) n
  rw [L.sum_B] at e
  refine ⟨sum_nonneg fun i hi => L.pos i (q.left hi),
    (sum_le_sum_of_subset_of_nonneg q.left fun i hi _ => L.pos i hi).trans_eq L.sum_A,
    ?_,sum_nonpos fun i hi => (L.neg i (q.right hi)).le⟩
  unfold b
  omega

theorem forceA (h : q.x < (p v.1).1) : v.1 = w.1 ∧ q.I = ∅ := by
  rcases q.startA with e|i
  · exact e
  · exact (h.not_ge (single_le_sum (fun a ha => L.pos a (q.left ha)) i)).elim

theorem forceB (h : (p v.2).1 < q.b) : v.2 = w.2 ∧ q.J = ∅ := by
  rcases q.startB with e|j
  · exact e
  · have e := single_le_sum (f := fun i => -(p i).1)
      (fun i hi => neg_nonneg.mpr (L.neg i (q.right hi)).le) j
    rw [sum_neg_distrib] at e
    exact (h.not_ge (neg_le_neg_iff.mp e)).elim

theorem turns (hv : v ∈ L.pairs) (hw : w ∈ L.pairs)
    (low : 0 ≤ y.1) (high : y.1 < span p v) :
    q.k = -1 ∨ q.k = 0 ∨ q.k = 1 := by
  have := q.range hw
  have e := q.entry
  have a := L.limits hv
  unfold span at high
  have m : -2 < q.k := by
    by_contra! k
    have := mul_le_mul_of_nonneg_right k L.positive.le
    omega
  have n : q.k < 2 := by
    by_contra! k
    have := mul_le_mul_of_nonneg_right k L.positive.le
    omega
  omega

end Arc
end Layout

end

end QuotaPlane
end
