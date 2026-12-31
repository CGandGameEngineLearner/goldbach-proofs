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
import Conjectures.Goldbach.SharpAvoidedMultipleWeights.PartD

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G K : Type*} [AddCommGroup G] {w : G} {q : ι → G} {s : Finset ι}
variable {c : G → K} {i j : ι}

theorem prefix_colors (c : G → K)
    (sep : ∀ t ⊆ s, ∀ u ⊆ t, u ≠ t → c (∑ i ∈ t, q i) ≠ c (∑ i ∈ u, q i)) :
    ∃ R : Finset K, R.card = s.card+1 ∧ ∀ x ∈ R, ∃ t ⊆ s, c (∑ i ∈ t, q i) = x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨{c 0},by simp,by simp⟩
  | @insert k t hk ih =>
    obtain ⟨R,n,h⟩ := ih fun u hu => sep u (hu.trans (subset_insert _ _))
    let z := c (∑ i ∈ insert k t, q i)
    have miss : z ∉ R := by
      intro hz
      obtain ⟨u,ut,v⟩ := h _ hz
      exact sep _ (Subset.refl _) _ (ut.trans (subset_insert _ _))
        (fun e => hk (ut (e.symm ▸ mem_insert_self k t))) v.symm
    refine ⟨insert z R,by rw [card_insert_of_notMem miss,n,card_insert_of_notMem hk],?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact ⟨_,Subset.rfl,rfl⟩
    obtain ⟨u,ut,v⟩ := h _ m
    exact ⟨u,ut.trans (subset_insert _ _),v⟩

theorem all_one_color [Fintype K] (diff : ∀ x y, c x = c y → ∃ k : ℤ, x-y = k • w)
    (avoid : ∀ t ⊆ s, t.Nonempty → t ≠ s → ∀ k : ℤ, (∑ i ∈ t, q i) ≠ k • w)
    (size : Fintype.card K ≤ s.card) (hi : i ∈ s) (hj : j ∈ s) : c (q i) = c (q j) := by
  by_cases ne : i = j
  · rw [ne]
  let t := (s.erase i).erase j
  have ts : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have it : i ∉ t := fun h => notMem_erase i s (mem_of_mem_erase h)
  have jt : j ∉ t := notMem_erase _ _
  have separate : ∀ u ⊆ t, ∀ v ⊆ u, v ≠ u → c (-(∑ k ∈ u, q k)) ≠ c (-(∑ k ∈ v, q k)) := by
    intro u ut v vu h e
    obtain ⟨k,hk⟩ := diff _ _ e.symm
    rw [neg_sub_neg] at hk
    have a : (u \ v).Nonempty := sdiff_nonempty.mpr (fun z => h (Subset.antisymm vu z))
    have sub : u \ v ⊆ t := sdiff_subset.trans ut
    apply avoid _ (sub.trans ts) a (fun z => it (sub (z.symm ▸ hi))) k
    rw [← hk,eq_sub_iff_add_eq,sum_sdiff vu]
  obtain ⟨R,n,h⟩ := prefix_colors (fun x => c (-x)) separate
  have stop (a b : ι) (ha : a ∈ s) (hb : b ∈ s) (at' : a ∉ t) (bt : b ∉ t) (ba : b ≠ a) :
      c (q a) ∉ R := by
    intro mem
    obtain ⟨u,ut,v⟩ := h _ mem
    obtain ⟨k,hk⟩ := diff _ _ v.symm
    have out : b ∉ insert a u := fun m => (mem_insert.mp m).elim ba fun d => bt (ut d)
    apply avoid _ (insert_subset ha (ut.trans ts)) (insert_nonempty _ _)
      (fun g => out (g.symm ▸ hb)) k
    rw [sum_insert (show a ∉ u from fun m => at' (ut m)),← sub_neg_eq_add]
    exact hk
  have one := stop i j hi hj it jt (Ne.symm ne)
  have two := stop j i hj hi jt it ne
  by_contra unequal
  have z := card_le_univ (insert (c (q i)) (insert (c (q j)) R))
  have miss : c (q i) ∉ insert (c (q j)) R := fun m => (mem_insert.mp m).elim unequal one
  rw [card_insert_of_notMem miss,card_insert_of_notMem two,n] at z
  have := card_erase_add_one (mem_erase.mpr ⟨Ne.symm ne,hj⟩)
  have := card_erase_add_one hi
  unfold t at z
  omega

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPair

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t : Finset ι} {f : ι → ℤ}
variable {q : ι → H} {r : ℤ} {v : H} {i j : ι}

def residuePair (hr : 0 < r) (v : H) (x : ℤ × H) : Fin r.toNat × H :=
  (⟨(x.1 % r).toNat,by
      have := Int.emod_nonneg x.1 hr.ne'
      have := Int.emod_lt_of_pos x.1 hr
      omega⟩,x.2 + (x.1/r) • v)

theorem residue_diff (hr : 0 < r) (v : H) (x y : ℤ × H)
    (same : residuePair hr v x = residuePair hr v y) :
    ∃ k : ℤ, x-y = k • (r,-v) := by
  obtain ⟨a,b⟩ := Prod.mk.inj same
  have z : (x.1 % r).toNat = (y.1 % r).toNat := congrArg Fin.val a
  have sub : x.1 % r = y.1 % r := by
    have := Int.emod_nonneg x.1 hr.ne'
    have := Int.emod_nonneg y.1 hr.ne'
    omega
  refine ⟨x.1/r-y.1/r,Prod.ext ?_ ?_⟩
  · change x.1-y.1 = (x.1/r-y.1/r) • r
    rw [zsmul_eq_mul,Int.cast_id,mul_comm,mul_sub]
    have := Int.emod_add_mul_ediv x.1 r
    have := Int.emod_add_mul_ediv y.1 r
    omega
  · change x.2-y.2 = (x.1/r-y.1/r) • (-v)
    rw [smul_neg,sub_smul]
    rw [show x.2 = y.2+(y.1/r) • v-(x.1/r) • v from eq_sub_of_add_eq b]
    abel

theorem no_return (a : Atom (fun i => (f i,q i)) s) (nz : ∀ i ∈ s, f i ≠ 0)
    (hr : 0 < r) (neg : ∀ i ∈ down s f, f i = -r) (tag : ∀ i ∈ down s f, q i = v)
    (t : Finset ι) (sub : t ⊆ up s f) (ne : t.Nonempty) (small : t ≠ up s f)
    (k : ℤ) : (∑ i ∈ t, (f i,q i)) ≠ k • (r,-v) := by
  intro eq
  rw [sum_pairs] at eq
  have h : (∑ i ∈ t, f i) = k*r := by
    simpa only [zsmul_eq_mul,Int.cast_id] using
      (show (∑ i ∈ t, f i) = k • r from congrArg Prod.fst eq)
  have z : (∑ i ∈ t, q i) = -(k • v) := by
    rw [← smul_neg]
    exact congrArg Prod.snd eq
  have total := ((pair_zero s f q).mp a.zero).1
  rw [signed_parts nz f,sum_eq_card_nsmul neg,nsmul_eq_mul,mul_neg] at total
  have lim := sum_le_sum_of_subset_of_nonneg (f := f) sub
    fun _ hi _ => (mem_filter.mp hi).2.le
  have pos : 0 < k*r := h ▸ sum_pos (fun _ hi => (mem_filter.mp (sub hi)).2) ne
  have kn := pos_of_mul_pos_left pos hr.le
  have cap : k ≤ (down s f).card := le_of_mul_le_mul_right (by omega) hr
  obtain ⟨u,ud,num⟩ := exists_subset_card_eq (show k.toNat ≤ (down s f).card by omega)
  have sep : Disjoint (up s f) u := disjoint_left.mpr fun _ hi hu =>
    (mem_filter.mp hi).2.not_ge (mem_filter.mp (ud hu)).2.le
  have both := union_subset (sub.trans (filter_subset ..)) (ud.trans (filter_subset ..))
  have full : t ∪ u = s := by
    apply a.least _ both (ne.mono subset_union_left)
    rw [pair_zero,sum_union (disjoint_of_subset_left sub sep),
      sum_union (disjoint_of_subset_left sub sep),h,z,
      sum_eq_card_nsmul (fun i hi => neg i (ud hi)),
      sum_eq_card_nsmul (fun i hi => tag i (ud hi)),num,nsmul_eq_mul,
      ← natCast_zsmul,Int.toNat_of_nonneg kn.le,mul_neg,add_neg_cancel,neg_add_cancel]
    exact ⟨rfl,rfl⟩
  apply small
  refine Subset.antisymm sub ?_
  intro i hi
  have hs := (mem_filter.mp hi).1
  rw [← full] at hs
  exact (mem_union.mp hs).resolve_right (disjoint_left.mp sep hi)

theorem positive_residue [Fintype H] (a : Atom (fun i => (f i,q i)) s)
    (nz : ∀ i ∈ s, f i ≠ 0) (hr : 0 < r)
    (neg : ∀ i ∈ down s f, f i = -r) (tag : ∀ i ∈ down s f, q i = v)
    (size : ((up s f).card:ℤ) = Fintype.card H*r)
    (hi : i ∈ up s f) (hj : j ∈ up s f) :
    ∃ k : ℤ, f i = f j+k*r ∧ q i = q j-k • v := by
  have card : Fintype.card (Fin r.toNat × H) ≤ (up s f).card := by
    rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
    have z : ((up s f).card:ℤ) = ((Fintype.card H*r.toNat:ℕ):ℤ) := by
      rw [Nat.cast_mul,Int.toNat_of_nonneg hr.le,size]
    omega
  obtain ⟨k,h⟩ := residue_diff hr v (f i,q i) (f j,q j)
    (all_one_color (residue_diff hr v) (no_return a nz hr neg tag) card hi hj)
  have z : f i-f j = k • r := congrArg Prod.fst h
  rw [zsmul_eq_mul,Int.cast_id] at z
  have y : q i-q j = k • (-v) := congrArg Prod.snd h
  rw [smul_neg] at y
  refine ⟨k,by omega,?_⟩
  rw [sub_eq_iff_eq_add.mp y]
  abel

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPair

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t : Finset ι} {f : ι → ℤ}
variable {q : ι → H} {r a : ℤ} {u v : H} {d : ℕ}

structure ResidueClass (f : ι → ℤ) (q : ι → H) (s : Finset ι)
    (r a : ℤ) (u v : H) : Prop where
  nz : ∀ i ∈ s, f i ≠ 0
  pos : 0 < r
  cop : IsCoprime r a
  neg : ∀ i ∈ down s f, f i = -r
  label : ∀ i ∈ down s f, q i = v
  every : ∀ i ∈ up s f, ∃ k : ℤ, f i = a+k*r ∧ q i = u-k • v

theorem positive_mem (nz : ∀ i ∈ s, f i ≠ 0) (ne : s.Nonempty)
    (z : ∑ i ∈ s, f i = 0) : (up s f).Nonempty := by
  rw [← down_neg]
  exact negative_mem (fun i hi => neg_ne_zero.mpr (nz _ hi)) ne (by rw [sum_neg_distrib,z,neg_zero])

namespace ResidueClass
variable (h : ResidueClass f q s r a u v)
include h

theorem values (ts : t ⊆ s) (z : ∑ i ∈ t, f i = 0) :
    ∃ l : ℤ, ((up t f).card:ℤ) = l*r ∧ (∑ i ∈ t, q i) = l • (r • u+a • v) := by
  have pos : up t f ⊆ up s f := filter_subset_filter _ ts
  have neg : down t f ⊆ down s f := filter_subset_filter _ ts
  have nz : ∀ i ∈ t, f i ≠ 0 := fun _ hi => h.nz _ (ts hi)
  let k (i : ι) := if e : i ∈ up t f then Classical.choose (h.every i (pos e)) else 0
  have terms (i : ι) (hi : i ∈ up t f) : f i = a+k i*r ∧ q i = u-k i • v := by
    rw [show k i = _ from dite_eq_left hi]
    exact Classical.choose_spec (h.every i (pos hi))
  let K := ∑ i ∈ up t f, k i
  have pay : ((up t f).card:ℤ)*a+(((down t f).card:ℤ)-K)*(-r) = 0 := by
    rw [signed_parts nz f,sum_congr rfl (fun i hi => (terms i hi).1),sum_add_distrib,
      sum_const,nsmul_eq_mul,← sum_mul,sum_eq_card_nsmul (fun i hi => h.neg i (neg hi)),
      nsmul_eq_mul] at z
    unfold K
    linarith only [z]
  obtain ⟨l,m,n⟩ := signed_counts h.cop pay
  have scale (b : Finset ι) : (∑ i ∈ b, k i • v) = (∑ i ∈ b, k i) • v := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert i b hi ih => rw [sum_insert hi,sum_insert hi,add_smul,ih]
  refine ⟨l,m,?_⟩
  rw [signed_parts nz q,sum_congr rfl (fun i hi => (terms i hi).2),sum_sub_distrib,
    sum_const,← natCast_zsmul,scale,sum_eq_card_nsmul (fun i hi => h.label i (neg hi)),
    ← natCast_zsmul,m,smul_add,← mul_smul,← mul_smul,← n,sub_smul]
  unfold K
  abel

theorem realize (z : ∑ i ∈ s, f i = 0) (size : ((up s f).card:ℤ) = d*r)
    (hd : 0 < d) (period : ExactPeriod d (r • u+a • v)) :
    Atom (fun i => (f i,q i)) s := by
  have hr := h.pos
  have big := mul_pos (show (0:ℤ) < d by omega) hr
  have ne := (card_pos.mp (show 0 < (up s f).card by omega)).mono (filter_subset _ _)
  refine ⟨ne,?_,?_⟩
  · obtain ⟨l,w,b⟩ := h.values Subset.rfl z
    have eq : l = d := mul_right_cancel₀ hr.ne' (w.symm.trans size)
    exact (pair_zero _ _ _).mpr ⟨z,by rw [b,eq,period.1]⟩
  intro t ts nt eq
  obtain ⟨zero,tag⟩ := (pair_zero _ _ _).mp eq
  obtain ⟨l,w,b⟩ := h.values ts zero
  have lp : 0 < l := by
    have pos := card_pos.mpr (positive_mem (f := f) (fun _ hi => h.nz _ (ts hi)) nt zero)
    exact pos_of_mul_pos_left (w ▸ (Nat.cast_pos.mpr pos : 0 < ((up t f).card:ℤ))) hr.le
  have dl : (d:ℤ) ≤ l := le_of_not_gt fun lt => period.2 l lp lt (b.symm.trans tag)
  have all : up t f = up s f := by
    have := mul_le_mul_of_nonneg_right dl hr.le
    exact eq_of_subset_of_card_le (filter_subset_filter _ ts) (by omega)
  by_contra bad
  have rem := sdiff_nonempty.mpr (show ¬ s ⊆ t from fun st => bad (Subset.antisymm ts st))
  obtain ⟨i,hi⟩ := positive_mem (fun _ h' => h.nz _ (mem_sdiff.mp h').1) rem (remove_zero ts z zero)
  obtain ⟨hit,gt⟩ := mem_filter.mp hi
  have at' : i ∈ up s f := mem_filter.mpr ⟨(mem_sdiff.mp hit).1,gt⟩
  rw [← all] at at'
  exact (mem_sdiff.mp hit).2 (mem_filter.mp at').1

end ResidueClass

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPair

noncomputable section

variable {ι H : Type*} [AddCommGroup H] [Fintype H] {s t : Finset ι} {f : ι → ℤ}
variable {q : ι → H} {r : ℤ} {d : ℕ}

def onePay (f : ι → ℤ) (i : ι) : ℤ := if 0 < f i then 1 else 0

theorem onePay_total : (∑ i ∈ t, onePay f i) = ((up t f).card:ℤ) := by
  unfold onePay up
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem one_bound (a : Atom (fun i => (f i,q i)) s)
    (nz : ∀ i ∈ s, f i ≠ 0) (hr : 0 < r) (step : ∀ i ∈ s, -r ≤ f i) :
    TagBound f q (onePay f) s (Fintype.card H) r := by
  refine ⟨a,fun _ _ z => z.finite,hr,?_⟩
  intro t ts z
  rw [onePay_total]
  obtain ⟨i,hi,large⟩ := (split_signs z (fun i hi => nz i (ts hi))).flip.peak
  exact large.trans (neg_le.mp (step _ (ts (mem_filter.mp hi).1)))

theorem one_side_bound (a : Atom (fun i => (f i,q i)) s)
    (nz : ∀ i ∈ s, f i ≠ 0) (hr : 0 < r) (step : ∀ i ∈ s, -r ≤ f i) :
    ((up s f).card:ℤ) ≤ Fintype.card H*r := by
  rw [← onePay_total]
  exact (one_bound a nz hr step).total

theorem one_classes (a : Atom (fun i => (f i,q i)) s)
    (nz : ∀ i ∈ s, f i ≠ 0) (hr : 0 < r) (step : ∀ i ∈ s, -r ≤ f i)
    (size : ((up s f).card:ℤ) = Fintype.card H*r) :
    ∃ x : ℤ, ∃ u v : H, ResidueClass f q s r x u v ∧
      ExactPeriod (Fintype.card H) (r • u+x • v) := by
  have h := one_bound a nz hr step
  have full : (Fintype.card H:ℤ)*r ≤ ∑ i ∈ s, onePay f i := by rw [onePay_total,size]
  have zero := ((pair_zero _ _ _).mp a.zero).1
  obtain ⟨B,b⟩ := packets zero
  have len := h.pieces full b
  have card (t : Finset ι) (ts : t ⊆ s) (small : Atom f t) : ((up t f).card:ℤ) = r :=
    onePay_total.symm.trans (h.tight full ts small)
  have fixed (t : Finset ι) (ts : t ⊆ s) (small : Atom f t) :
      ∀ i ∈ down t f, -f i = ((up t f).card:ℤ) := by
    apply (split_signs small (fun i hi => nz i (ts hi))).flip.fixed
    intro i hi
    rw [card _ ts small]
    exact neg_le.mp (step i (ts (mem_filter.mp hi).1))
  have neg : ∀ i ∈ down s f, f i = -r := by
    intro i hi
    obtain ⟨t,ts,it,small⟩ := marked zero (mem_filter.mp hi).1
    have e := fixed _ ts small _ (mem_filter.mpr ⟨it,(mem_filter.mp hi).2⟩)
    rw [card _ ts small] at e
    omega
  obtain ⟨j,hj⟩ := negative_mem nz a.nonempty zero
  have label : ∀ i ∈ down s f, q i = q j := by
    intro i hi
    apply b.same_tag a len.ge (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((neg i hi).trans (neg j hj).symm)
    intro t ht
    obtain ⟨k,hk⟩ := ((b.small _ ht).both (fun i e => nz i (b.sub ht e))).2
    have sub : down t f ⊆ down s f := filter_subset_filter _ (b.sub ht)
    exact ⟨k,(mem_filter.mp hk).1,(neg k (sub hk)).trans (neg _ hi).symm⟩
  obtain ⟨i,hi⟩ := positive_mem nz a.nonempty zero
  obtain ⟨t,ts,it,small⟩ := marked zero (mem_filter.mp hi).1
  have cop : IsCoprime r (f i) := by
    have z := (split_signs small (fun i e => nz i (ts e))).flip.saturated
      (fixed _ ts small) i (mem_filter.mpr ⟨it,(mem_filter.mp hi).2⟩)
    rwa [card _ ts small] at z
  have shape : ResidueClass f q s r (f i) (q i) (q j) :=
    ⟨nz,hr,cop,neg,label,fun _ hk => positive_residue a nz hr neg label size hk hi⟩
  refine ⟨_,_,_,shape,constant_period (b.labels a) len ?_⟩
  intro u hu
  obtain ⟨l,n,z⟩ := shape.values (b.sub hu) (b.small _ hu).zero
  have eq : l = 1 := mul_right_cancel₀ hr.ne'
    (n.symm.trans ((card u (b.sub hu) (b.small _ hu)).trans (one_mul r).symm))
  rw [z,eq,one_smul]

theorem one_side_iff [NeZero d] (tag : ι → ZMod d)
    (nz : ∀ i ∈ s, f i ≠ 0) (hr : 0 < r) (step : ∀ i ∈ s, -r ≤ f i) :
    (Atom (fun i => (f i,tag i)) s ∧ ((up s f).card:ℤ) = d*r) ↔
    ((∑ i ∈ s, f i) = 0 ∧ ((up s f).card:ℤ) = d*r ∧
      ∃ x : ℤ, ∃ u v : ZMod d, ResidueClass f tag s r x u v ∧ ExactPeriod d (r • u+x • v)) := by
  constructor
  · rintro ⟨a,n⟩
    refine ⟨((pair_zero _ _ _).mp a.zero).1,n,?_⟩
    have := one_classes a nz hr step (by rwa [ZMod.card])
    rwa [ZMod.card] at this
  rintro ⟨z,n,x,u,v,h,w⟩
  exact ⟨h.realize z n (Nat.pos_of_ne_zero (NeZero.ne d)) w,n⟩

end

end QuotaPair
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

open QuotaPair

variable {ι H Q : Type} [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → ℤ × H} {g : ℤ × H} {π : ℤ × H →+ Q}
variable {A B : Finset ι} {p r P : ℤ} {d : ℕ}

theorem Axis.product (a : Axis (step H) g π) (onto : Function.Surjective π)
    (cap : Cap H d) : Cap Q (g.1.toNat*d) := by
  let x := g.1.toNat
  have pos : 0 < g.1 := a.pos
  have ex : (x:ℤ) = g.1 := Int.toNat_of_nonneg pos.le
  have nx : NeZero x := ⟨by omega⟩
  let φ := (Int.castAddHom (ZMod x)).comp (step H)
  let lift := π.comp (AddMonoidHom.inr ℤ H)
  have factor (z : ℤ × H) (zero : φ z = 0) : ∃ k, lift k = π z := by
    change (z.1 : ZMod x) = 0 at zero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ex] at zero
    obtain ⟨c,e⟩ := zero
    have eq : (0,(z-c • g).2) = z-c • g :=
      Prod.ext (by dsimp; rw [e,mul_comm,sub_self]) rfl
    exact ⟨(z-c • g).2,by change π (0,(z-c • g).2) = _; rw [eq,a.shift]⟩
  have dc := cyclic_cap x
  have h := descent π onto φ lift factor dc (standard dc) cap
  have hd : 1 ≤ d := by
    have z : Atom (fun _ : ℕ => (0:H)) {0} := by
      refine ⟨singleton_nonempty _,by simp,?_⟩
      rintro t sub ⟨i,hi⟩ _
      have hit := mem_singleton.mp (sub hi)
      exact Subset.antisymm sub (singleton_subset_iff.mpr (hit ▸ hi))
    simpa using cap _ _ _ z
  have eq : x + (d-1)*x = g.1.toNat*d := by
    rw [← one_add_mul,show 1+(d-1) = d by omega,mul_comm]
  rwa [eq] at h

theorem Data.prior (e : Data f (step H) A B p r P) (cap : Cap H d) :
    (B.card:ℤ) ≤ d*p := by
  let a := fun i => (f i).1
  let g : ι → ℤ := fun i => if a i < 0 then 1 else 0
  have sum (t : Finset ι) : (∑ i ∈ t, g i) = ((down t a).card:ℤ) := by
    unfold g down
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have left (i : ι) (hi : i ∈ A) : 0 < a i ∧ a i ≤ p := e.pos i hi
  have right (i : ι) (hi : i ∈ B) : a i < 0 := (e.neg i hi).2
  have eq : down (A ∪ B) a = B := by
    ext i
    rw [down,mem_filter,mem_union]
    refine ⟨fun h => h.1.resolve_left (fun hi => (left i hi).1.not_gt h.2),
      fun hi => ⟨Or.inr hi,right i hi⟩⟩
  have atom : Atom (fun i => (a i,(f i).2)) (A ∪ B) := e.atom
  rw [← eq,← sum]
  apply atom.multiply (fun s q h => cap _ s q h) e.hp.le
  intro t sub small
  have nz (i : ι) (hi : i ∈ t) : a i ≠ 0 :=
    (mem_union.mp (sub hi)).elim (fun hu => (left _ hu).1.ne') (fun hb => (right _ hb).ne)
  obtain ⟨i,hi,num⟩ := (split_signs small nz).peak
  have pos := mem_filter.mp hi
  have ia := (mem_union.mp (sub pos.1)).resolve_right (fun hb => pos.2.not_gt (right i hb))
  rw [sum]
  exact num.trans (left _ ia).2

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

variable {ι H Q : Type} [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → ℤ × H} {g : ℤ × H} {π : ℤ × H →+ Q} {A B : Finset ι}
variable {p d : ℕ} {r P : ℤ} {D : ℕ → ℕ}

def Bounds (H : Type) [AddCommGroup H] (D : ℕ → ℕ) : Prop :=
  ∀ g : ℤ × H, 0 < g.1 → Cap ((ℤ × H) ⧸ AddSubgroup.zmultiples g) (D g.1.toNat)

theorem linear (cap : Cap H d) : Bounds H (fun u => u*d) :=
  fun g pos => (line pos).product (surject g) cap

theorem Axis.transfer (a : Axis (step H) g π) (atom : Atom (fun i => π (f i)) B) :
    Atom (fun i => project g (f i)) B := by
  have iff (t : Finset ι) :
      (∑ i ∈ t, project g (f i)) = 0 ↔ (∑ i ∈ t, π (f i)) = 0 := by
    rw [← map_sum,← map_sum,(line (show 0 < g.1 from a.pos)).kernel,a.kernel]
  exact ⟨atom.nonempty,(iff B).mpr atom.zero,fun t sub ne z => atom.least t sub ne ((iff t).mp z)⟩

variable [Fintype H]

theorem build (p : ℕ) (mono : Monotone D) (lim : Bounds H D) :
    Catalog (step H) p (Fintype.card H) D := by
  refine ⟨by exact_mod_cast Fintype.card_pos,fun _ _ le => mono le,?_⟩
  intro u _ _ g hg top
  have pos : 0 < g.1 := hg
  have le : g.1 ≤ u := top
  obtain ⟨fin,size⟩ := (line pos).size (surject g)
  refine ⟨_,_,fin,project g,line pos,?_,?_⟩
  · rw [size]
    exact mul_le_mul_of_nonneg_right le (by omega)
  intro α s a h
  exact (lim g pos α s a h).trans (mono (by omega))

theorem Data.limit (e : Data f (step H) A B p r P) (cap : Cap H d)
    (mono : Monotone D) (lim : Bounds H D)
    (big : threshold p (Fintype.card H) ((d:ℤ)*p) D < P) : B.card ≤ D p :=
  (build p mono lim).count e (e.prior cap) big

theorem Data.shape (e : Data f (step H) A B p r P) (cap : Cap H d)
    (mono : Monotone D) (lim : Bounds H D)
    (big : threshold p (Fintype.card H) ((d:ℤ)*p) D < P)
    (full : ((D p:ℤ)-1)*r+p-1 < P) :
    ∃ g : ℤ × H, 0 < g.1 ∧ g.1 ≤ p ∧ B.card = D p ∧ D g.1.toNat = D p ∧
      (p:ℤ) < 2*g.1 ∧ (∀ i ∈ A, f i = g) ∧ Atom (fun i => project g (f i)) B := by
  obtain ⟨g,Q,i,π,a,_,eq,large,same,atom⟩ :=
    (build p mono lim).peak e (e.prior cap) big full
  have pos : 0 < g.1 := a.pos
  have ne : A.Nonempty := by
    have high := sum_neg (fun j hj => (e.neg j hj).2) e.neg_live
    have left := e.positive
    by_contra empty
    rw [not_nonempty_iff_eq_empty] at empty
    rw [empty,sum_empty,e.mass] at left
    omega
  obtain ⟨j,hj⟩ := ne
  have top : g.1 ≤ p := by rw [← same j hj]; exact (e.pos j hj).2
  have projected := a.transfer atom
  have le := lim g pos ι B _ projected
  have hi := mono (show g.1.toNat ≤ p by omega)
  exact ⟨g,pos,top,eq,by omega,large,same,projected⟩

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q H : Type} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ} {g : G}
variable {s t b r : Finset ι} {d : ℕ} {p c : ℤ}

theorem signed_le (pos : ∀ i ∈ s, -p ≤ w (f i) ∧ w (f i) ≤ p)
    (ts : t ⊆ s) (r : Finset ι) (i : ι) (hi : i ∈ t) :
    w (change f r i) ≤ p := by
  obtain ⟨lo,up⟩ := pos i (ts hi)
  by_cases mem : i ∈ r <;> simp only [change,mem,ite_true,ite_false,map_neg] <;> omega

theorem signed_bound (cap : Cap Q d) (hp : 0 ≤ p)
    (pos : ∀ i ∈ s, -p ≤ w (f i) ∧ w (f i) ≤ p) :
    Bound f s w π (d*p) := by
  intro t ts r _ a
  rw [map_sum]
  have est := sum_le_sum (s := t) (signed_le pos ts r)
  rw [sum_const,nsmul_eq_mul] at est
  exact est.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap ι t _ a) hp)

theorem rounded_bound (ax : Axis w g π) {M : ℤ}
    (lim : Bound f s w π M) (top : M < (c+2)*w g) :
    Bound f s w π ((c+1)*w g) := by
  intro t ts r rt a
  have z := a.zero
  rw [← map_sum] at z
  obtain ⟨j,e⟩ := (ax.kernel _).mp z
  have le := (lim t ts r rt a).trans_lt top
  rw [e,map_zsmul,zsmul_eq_mul,Int.cast_id] at le ⊢
  have := (mul_lt_mul_iff_left₀ ax.pos).mp le
  exact mul_le_mul_of_nonneg_right (by omega) ax.pos.le

theorem heavy (ax : Axis w g π) (cap : Cap Q d) (hp : 0 ≤ p)
    (pos : ∀ i ∈ s, -p ≤ w (f i) ∧ w (f i) ≤ p)
    (same : ∀ i ∈ b, f i = g) (dis : Disjoint s b)
    (wide : (d:ℤ)*p < ((b.card:ℤ)+2)*w g) :
    ∀ t ⊆ s, Full f (t ∪ b) w π :=
  (full_iff ax same dis).mpr (rounded_bound ax (signed_bound cap hp pos) wide)

theorem bulk (ax : Axis w g π) (cap : Cap Q d) (hp : 0 ≤ p)
    (pos : ∀ i ∈ s, -p ≤ w (f i) ∧ w (f i) ≤ p)
    (same : ∀ i ∈ b, f i = g) (sub : b ⊆ s)
    (wide : (d:ℤ)*p < ((b.card:ℤ)+2)*w g) : Full f s w π := by
  have h := heavy ax cap hp (s := s \ b) (fun i hi => pos i (mem_sdiff.mp hi).1)
    same sdiff_disjoint wide _ Subset.rfl
  rwa [sdiff_union_of_subset sub] at h

theorem common {z : ι → ℤ × H} {u : ℤ × H}
    (hu : 0 < u.1) (cap : Cap H d) (hp : 0 ≤ p)
    (pos : ∀ i ∈ s, -p ≤ (z i).1 ∧ (z i).1 ≤ p)
    (same : ∀ i ∈ b, z i = u) (sub : b ⊆ s)
    (wide : (d:ℤ)*p ≤ (b.card:ℤ)+1) : Full z s (step H) (project u) := by
  refine bulk (line hu) (linear cap u hu) hp pos same sub ?_
  rw [Nat.cast_mul,Int.toNat_of_nonneg hu.le,first,mul_assoc,mul_comm _ u.1]
  exact (mul_lt_mul_iff_right₀ hu).mpr (by omega)

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q H : Type} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]
variable {π : G →+ Q} {w : G →+ ℤ} {g : G}
variable {s : Finset ι} {p c : ℤ} {d : ℕ}

def Universal (w : G →+ ℤ) (π : G →+ Q) (g : G) (p c : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → G),
    (∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p) → Bridge f s w π g c

def PositiveLimit (w : G →+ ℤ) (π : G →+ Q) (p M : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → G),
    (∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p) →
    Atom (fun i => π (f i)) s → w (∑ i ∈ s, f i) ≤ M

theorem Universal.limit (h : Universal w π g p c) (ax : Axis w g π) (hc : 0 ≤ c) :
    PositiveLimit w π p ((c+1)*w g) := by
  intro α t f legal atom
  have bound : Bound f t w π ((c+1)*w g) := necessary ax hc
    (fun u ut => h α u f (fun i hi => legal i (ut hi)))
  have old : change f ∅ = f := by funext i; simp [change]
  have e := bound t Subset.rfl ∅ (empty_subset _) (by rwa [old])
  rwa [old] at e

theorem PositiveLimit.signed {M : ℤ} (h : PositiveLimit w π p M)
    (lifts : ∀ q, ∃ z, π z = q ∧ 0 < w z ∧ w z ≤ p) {f : ι → G}
    (legal : ∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p) : Bound f s w π M := by
  intro t ts r _ atom
  choose up proj good using lifts
  let z (i : ι) := if i ∈ r then up (π (change f r i)) else f i
  have values (i : ι) : π (z i) = π (change f r i) := by
    by_cases mem : i ∈ r
    · simpa only [z,mem,ite_true] using proj (π (change f r i))
    simp [z,mem,change]
  have inrange (i : ι) (hi : i ∈ t) : 0 < w (z i) ∧ w (z i) ≤ p := by
    by_cases mem : i ∈ r
    · simpa only [z,mem,ite_true] using good (π (change f r i))
    simpa only [z,mem,ite_false] using legal i (ts hi)
  have less (i : ι) (hi : i ∈ t) : w (change f r i) ≤ w (z i) := by
    by_cases mem : i ∈ r
    · have := (inrange i hi).1
      have := (legal i (ts hi)).1
      rw [change,ite_eq_left mem,map_neg]
      omega
    simp [z,change,mem]
  have eq : (fun i => π (z i)) = fun i => π (change f r i) := funext values
  refine le_trans ?_ (h ι t z inrange (by rwa [eq]))
  rw [map_sum,map_sum]
  exact sum_le_sum less

theorem universal_iff (ax : Axis w g π) (hc : 0 ≤ c)
    (lifts : ∀ q, ∃ z, π z = q ∧ 0 < w z ∧ w z ≤ p) :
    Universal w π g p c ↔ PositiveLimit w π p ((c+1)*w g) :=
  ⟨fun u => u.limit ax hc,fun h _ _ _ ok => (h.signed lifts ok).bridge ax Subset.rfl⟩

theorem dual {u : ℤ × H} (hu : 0 < u.1) (bound : u.1 ≤ p) (hc : 0 ≤ c) :
    Universal (step H) (project u) u p c ↔ PositiveLimit (step H) (project u) p ((c+1)*u.1) := by
  apply universal_iff (line hu) hc
  intro q
  obtain ⟨z,eq,lo,hi⟩ := (line hu).window (surject u) q 1
  exact ⟨z,eq,by rw [first]; omega,by rw [first]; omega⟩

def AnyDirection (H : Type) [AddCommGroup H] (p c : ℤ) : Prop :=
  ∀ u : ℤ × H, 0 < u.1 → u.1 ≤ p → Universal (step H) (project u) u p c

theorem any_iff (hp : 0 < p) (hc : 0 ≤ c) (cap : Cap H d) (hit : Attained H d) :
    AnyDirection H p c ↔ (d:ℤ)*p ≤ c+1 := by
  constructor
  · intro a
    obtain ⟨α,t,q,atom,size⟩ := hit
    let u : ℤ × H := (1,0)
    let f (i : α) : ℤ × H := (p,q i)
    have eq (r : Finset α) :
        (∑ i ∈ r, project u (f i)) = 0 ↔ (∑ i ∈ r, q i) = 0 := by
      rw [← map_sum,(line (g := u) (by exact one_pos)).kernel,
        show f = fun i => (p,q i) from rfl,sum_pairs]
      constructor
      · rintro ⟨j,e⟩
        simpa [u] using congrArg Prod.snd e
      intro z
      exact ⟨∑ _i ∈ r, p,by simp [u,z]⟩
    have good : Atom (fun i => project u (f i)) t :=
      ⟨atom.nonempty,(eq t).mpr atom.zero,fun r rt ne z => atom.least r rt ne ((eq r).mp z)⟩
    have top := (a u one_pos (show 1 ≤ p by omega)).limit (line one_pos) hc α t f
      (fun _ _ => ⟨hp,le_rfl⟩) good
    rw [map_sum] at top
    change (∑ _i ∈ t, p) ≤ (c+1)*1 at top
    rwa [sum_const,nsmul_eq_mul,size,mul_one] at top
  intro le u hu _ α t f legal
  have lim := signed_bound (π := project u) (w := step H) (s := t) (f := f)
    (linear cap u hu) hp.le (fun i hi => ⟨by have := (legal i hi).1; omega,(legal i hi).2⟩)
  apply Bound.bridge _ (line hu) Subset.rfl
  apply rounded_bound (line hu) lim
  rw [Nat.cast_mul,Int.toNat_of_nonneg hu.le,first,mul_assoc,mul_comm _ u.1]
  exact (mul_lt_mul_iff_right₀ hu).mpr (by omega)

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber QuotaMoves.PacketSum

namespace QuotaMoves.Transfer

noncomputable section

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {g : G} {π : G →+ Q} {w : G →+ ℤ} {s t : Finset ι}
variable {p c : ℤ} {k d : ℕ}

theorem Allowed.sub (ok : Allowed f s w p) (sub : t ⊆ s) : Allowed f t w p :=
  fun i hi => ok i (sub hi)

theorem Allowed.weigh (ok : Allowed f s w p) : w (∑ i ∈ s, f i) ≤ (s.card:ℤ)*p := by
  rw [map_sum]
  have h := sum_le_sum fun i hi => (ok i hi).2
  rwa [sum_const,nsmul_eq_mul] at h

theorem Blocked.gap (bad : Blocked f s g c) (ok : Allowed f s w p) (ax : Axis w g π)
    (sub : t ⊆ s) (live : t.Nonempty) (z : π (∑ i ∈ t, f i) = 0) :
    (c+1)*w g < w (∑ i ∈ t, f i) := by
  obtain ⟨j,e⟩ := (ax.kernel _).mp z
  have pos : 0 < w (∑ i ∈ t, f i) := by
    rw [map_sum]
    exact sum_pos (fun i hi => (ok i (sub hi)).1) live
  rw [e,map_zsmul,zsmul_eq_mul,Int.cast_id] at pos ⊢
  have lo := (mul_pos_iff_of_pos_right ax.pos).mp pos
  exact (mul_lt_mul_iff_left₀ ax.pos).mpr (lt_of_not_ge fun h => bad t sub j lo h e)

theorem Blocked.long (bad : Blocked f s g c) (ok : Allowed f s w p) (ax : Axis w g π)
    (hp : 0 ≤ p) (many : (k:ℤ)*p ≤ (c+1)*w g) (sub : t ⊆ s) (live : t.Nonempty)
    (z : π (∑ i ∈ t, f i) = 0) : k < t.card := by
  by_contra! le
  exact (bad.gap ok ax sub live z).not_ge
    ((ok.sub sub).weigh.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast le) hp).trans many))

theorem Blocked.free (bad : Blocked f s g c) (ok : Allowed f s w p) (ax : Axis w g π)
    {M : ℤ} (bound : PositiveLimit w π p M) (many : M ≤ (c+1)*w g) :
    Avoids (fun i => π (f i)) s := by
  rintro t sub ⟨i,hi⟩ z
  obtain ⟨u,ut,_,a⟩ := marked z hi
  have zero : π (∑ j ∈ u, f j) = 0 := by rw [map_sum]; exact a.zero
  exact (bad.gap ok ax (ut.trans sub) a.nonempty zero).not_ge
    ((bound _ _ _ (ok.sub (ut.trans sub)) a).trans many)

theorem free_blocked (free : Avoids (fun i => π (f i)) s) (ax : Axis w g π) :
    Blocked f s g c := by
  intro t sub j lo _ eq
  rcases t.eq_empty_or_nonempty with rfl|live
  · have e := congrArg w eq
    rw [sum_empty,map_zero,map_zsmul,zsmul_eq_mul,Int.cast_id] at e
    exact (mul_pos lo ax.pos).ne e
  exact free t sub live (by rw [← map_sum,eq,map_zsmul,ax.vanish,smul_zero])

theorem atom_blocked (atom : Atom (fun i => π (f i)) s) (ax : Axis w g π)
    (big : (c+1)*w g < w (∑ i ∈ s, f i)) : Blocked f s g c := by
  intro t sub j lo hi eq
  have live : t.Nonempty := by
    by_contra! empty
    have e := congrArg w eq
    rw [empty,sum_empty,map_zero,map_zsmul,zsmul_eq_mul,Int.cast_id] at e
    exact (mul_pos lo ax.pos).ne e
  have full := atom.least _ sub live (by rw [← map_sum,eq,map_zsmul,ax.vanish,smul_zero])
  rw [← full,eq,map_zsmul,zsmul_eq_mul,Int.cast_id] at big
  exact big.not_ge (mul_le_mul_of_nonneg_right hi ax.pos.le)

variable {v : ι → ℤ × H} {a : ℤ × H} {x : ℕ}

def work (x : ℕ) (v : ι → ℤ × H) (s : Finset ι) :=
  credit x (fun i => ((v i).1 : ZMod x)) s

omit [AddCommGroup H] in
theorem work_ge (hx : 0 < x) (v : ι → ℤ × H) (s : Finset ι) :
    s.card ≤ work x v s := credit_ge hx _ _

theorem from_work (size : a.1 = x) (hx : 0 < x) (last : Brief H k d) (hd : 0 < d)
    (large : x*d ≤ work x v s) :
    ∃ t ⊆ s, t.Nonempty ∧ project a (∑ i ∈ t, v i) = 0 ∧ t.card ≤ k*x := by
  have pos : 0 < a.1 := by omega
  have nx : NeZero x := ⟨hx.ne'⟩
  let φ := (Int.castAddHom (ZMod x)).comp (step H)
  let lift := (project a).comp (AddMonoidHom.inr ℤ H)
  have factor (z : ℤ × H) (zero : φ z = 0) : ∃ l, lift l = project a z := by
    change (z.1 : ZMod x) = 0 at zero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← size] at zero
    obtain ⟨j,e⟩ := zero
    have eq : (0,(z-j • a).2) = z-j • a :=
      Prod.ext (by dsimp; rw [e,mul_comm,sub_self]) rfl
    exact ⟨(z-j • a).2,by change project a (0,(z-j • a).2) = _; rw [eq,(line pos).shift]⟩
  apply descend (project a) φ lift factor (brief (cyclic_cap x)) hx last
  rw [← one_add_mul,show 1+(d-1) = d by omega,mul_comm]
  exact large

theorem Blocked.work_lt (bad : Blocked v s a c) (ok : Allowed v s (step H) p)
    (size : a.1 = x) (hx : 0 < x) (last : Brief H k d) (hd : 0 < d)
    (hp : 0 ≤ p) (many : (k:ℤ)*p ≤ c+1) : work x v s < x*d := by
  by_contra! large
  obtain ⟨u,us,live,z,le⟩ := from_work size hx last hd large
  have bound : ((k*x:ℕ):ℤ)*p ≤ (c+1)*step H a := by
    rw [Nat.cast_mul,first,size,mul_right_comm]
    exact mul_le_mul_of_nonneg_right many (by omega)
  exact (bad.long ok (line (by omega : 0 < a.1)) hp bound us live z).not_ge le

theorem free_work_lt (free : Avoids (fun i => project a (v i)) s)
    (size : a.1 = x) (hx : 0 < x) (cap : Cap H d) (hd : 0 < d) : work x v s < x*d := by
  by_contra! large
  obtain ⟨u,us,live,z,_⟩ := from_work size hx (brief cap) hd large
  exact free u us live (by rwa [← map_sum])

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Transfer

noncomputable section

variable {ι H : Type} [AddCommGroup H] {v : ι → ℤ × H} {s : Finset ι}
variable {p x k d : ℕ} {c L : ℤ}

def Every (H : Type) [AddCommGroup H] (p : ℕ) (c L : ℤ) : Prop :=
  ∀ a : ℤ × H, 0 < a.1 → a.1 ≤ p → Stable (step H) p a c L

theorem every_iff (hc : 0 ≤ c) : Every H p c L ↔
    ∀ a : ℤ × H, 0 < a.1 → a.1 ≤ p → Limit (step H) p a c L := by
  exact ⟨fun all' a pos hi => (stable_iff hc pos).mp (all' a pos hi),
    fun all' a pos hi => (all' a pos hi).stable⟩

theorem full_cost (hp : 2 ≤ p) (ok : Allowed v s (step H) p) :
    step H (∑ i ∈ s, v i) ≤ ((p:ℤ)-1)*work p v s := by
  have ge : 0 ≤ (p:ℤ)-1 := by omega
  rw [map_sum,work,credit,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [first]
  have le : (v i).1 ≤ p := (ok i hi).2
  by_cases eq : (v i).1 = p
  · rw [eq,Int.cast_natCast,ZMod.natCast_self,ite_eq_left rfl]
    exact le_mul_of_one_le_left (by omega) (by omega)
  have lo : 1 ≤ (if ((v i).1 : ZMod p) = 0 then p else 1 : ℕ) := by split <;> omega
  exact le_trans (show (v i).1 ≤ (p:ℤ)-1 by omega)
    (le_mul_of_one_le_right ge (by exact_mod_cast lo))

theorem joint_cost (hp : 2 ≤ p) (ok : Allowed v s (step H) p) :
    ((p:ℤ)-1)*step H (∑ i ∈ s, v i) ≤
      (s.card:ℤ)*(p*(p-2:ℤ)) + work p v s := by
  have ge : 0 ≤ (p:ℤ)-1 := by omega
  rw [map_sum,mul_sum,work,credit,Nat.cast_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [first]
  have le : (v i).1 ≤ p := (ok i hi).2
  by_cases eq : (v i).1 = p
  · rw [eq,Int.cast_natCast,ZMod.natCast_self,ite_eq_left rfl]
    exact le_of_eq (by ring)
  have lo : 1 ≤ (if ((v i).1 : ZMod p) = 0 then p else 1 : ℕ) := by split <;> omega
  apply (mul_le_mul_of_nonneg_left (show (v i).1 ≤ (p:ℤ)-1 by omega) ge).trans
  rw [show ((p:ℤ)-1)*(p-1) = p*(p-2:ℤ)+1 by ring]
  exact add_le_add_right (by exact_mod_cast lo) _

theorem upper (hp : 2 ≤ p) (hd : 0 < d) (last : Brief H k d) (many : (k:ℤ)*p ≤ c+1)
    (large : ((p:ℤ)-1)*(p*(d:ℤ)-2) ≤ L) : Every H p c L := by
  intro a pos hi
  apply Limit.stable
  intro α s v ok bad
  let x := a.1.toNat
  have size : a.1 = x := (Int.toNat_of_nonneg pos.le).symm
  have hx : 0 < x := by omega
  have bound := bad.work_lt ok size hx last hd (by omega) many
  have more : 0 ≤ (p:ℤ)*d-1 := by
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d by omega) (show 0 ≤ (p:ℤ) by omega)
    omega
  rw [show step H a = a.1 from rfl,size]
  by_cases eq : x = p
  · rw [eq] at bound
    have le : (work p v s:ℤ) ≤ (p:ℤ)*d-1 := by omega
    have t := (full_cost hp ok).trans (mul_le_mul_of_nonneg_left le (by omega))
    have z : ((p:ℤ)-1)*(p*(d:ℤ)-1) = (p-1)*(p*(d:ℤ)-2)+p-1 := by ring
    rw [eq]
    linarith only [large,t,z]
  have len := (work_ge hx v s).trans_lt bound
  have t := ok.weigh.trans (mul_le_mul_of_nonneg_right
    (show (s.card:ℤ) ≤ (x:ℤ)*d-1 by omega) (by omega))
  have e := mul_le_mul_of_nonneg_right (show (x:ℤ) ≤ (p:ℤ)-1 by omega) more
  linarith

theorem upper_one (hd : 0 < d) (last : Brief H k d) (many : (k:ℤ) ≤ c+1)
    (large : (d:ℤ)-1 ≤ L) : Every H 1 c L := by
  intro a pos hi
  apply Limit.stable
  intro α s v ok bad
  have eq : a.1 = (1:ℕ) := by omega
  have bound := bad.work_lt ok eq (by decide) last hd (by omega) (by simpa using many)
  have len := (work_ge (by decide : 0 < 1) v s).trans_lt bound
  have := ok.weigh
  rw [show step H a = a.1 from rfl]
  omega

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

open PacketSum

variable {ι G H K : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing K]
variable {s t : Finset ι} {p : ι → G} {q : ι → H}
variable {B : Finset (Finset ι)} {d : ℕ} {i j k : ι}

theorem Atom.exchange (a : Atom (fun i => (p i,q i)) s)
    (hi : i ∈ s) (hk : k ∈ s) (e : p i = p k) :
    Atom (fun l => (p l,q (Equiv.swap i k l))) s := by
  let F := Equiv.swap i k
  have perm (l : ι) : p l = p (F l) := by
    by_cases il : l = i
    · rw [il,show F i = k from Equiv.swap_apply_left ..,e]
    by_cases kl : l = k
    · rw [kl,show F k = i from Equiv.swap_apply_right ..,e]
    rw [show F l = l from Equiv.swap_apply_of_ne_of_ne il kl]
  have stay (u : Finset ι) (sub : u ⊆ s) : u.image F ⊆ s := by
    intro l hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
    by_cases iv : v = i
    · rwa [iv,show F i = k from Equiv.swap_apply_left ..]
    by_cases kv : v = k
    · rwa [kv,show F k = i from Equiv.swap_apply_right ..]
    rw [show F v = v from Equiv.swap_apply_of_ne_of_ne iv kv]
    exact sub hv
  have total (u : Finset ι) :
      (∑ l ∈ u, (p l,q (F l))) = ∑ l ∈ u.image F, (p l,q l) := by
    rw [sum_image F.injective.injOn]
    exact sum_congr rfl fun l _ => by rw [← perm]
  have size (u : Finset ι) := card_image_of_injective u F.injective
  refine ⟨a.nonempty,?_,?_⟩
  · rw [total,eq_of_subset_of_card_le (stay s Subset.rfl) (size s).ge]
    exact a.zero
  intro u sub ne z
  rw [total] at z
  have full := a.least _ (stay u sub) (ne.image F) z
  exact eq_of_subset_of_card_le sub ((congrArg Finset.card full).symm.trans (size u)).le

theorem Packets.uniform (b : Packets p s B) (a : Atom (fun i => (p i,q i)) s)
    (c : Ceiling K (Finset ι) H d) (χ : H →+ K) (size : d ≤ B.card)
    (ht : t ∈ B) (hi : i ∈ t) (hj : j ∈ t) (diff : i ≠ j) (e : p i = p j)
    (every : ∀ u ∈ B, ∃ k ∈ u, p k = p i)
    (hk : k ∈ s) (same : p k = p i) : χ (q k) = χ (q i) := by
  have eq := b.image_inside a c χ size ht hi hj e every
  by_cases kj : k = j
  · subst k; exact eq.symm
  have x := b.image_inside (a.exchange (b.sub ht hi) hk same.symm) c χ size ht hi hj e every
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne diff.symm (Ne.symm kj)] at x
  exact x.trans eq.symm

end

end QuotaMoves
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

def count (s : Finset ι) (f : ι → ℤ) (v : ℤ) : ℤ :=
  ((s.filter (fun i => f i = v)).card:ℤ)

def odds (s : Finset ι) (f : ι → ℤ) : ℤ := ∑ i ∈ down s f, (-f i) % 2

structure Data (f : ι → ℤ) (s : Finset ι) : Prop where
  nz : ∀ i ∈ s, f i ≠ 0
  lim : ∀ i ∈ s, f i ≤ 2
  zero : (∑ i ∈ s, f i) = 0

theorem count_sum (s : Finset ι) (f : ι → ℤ) (v : ℤ) :
    count s f v = ∑ i ∈ s, if f i = v then 1 else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,count]

theorem count_nonneg (s : Finset ι) (f : ι → ℤ) (v : ℤ) : 0 ≤ count s f v := by
  unfold count; omega

theorem down_sum (s : Finset ι) (f : ι → ℤ) :
    ((down s f).card:ℤ) = ∑ i ∈ s, if f i < 0 then 1 else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,down]

theorem odds_bounds (s : Finset ι) (f : ι → ℤ) :
    0 ≤ odds s f ∧ odds s f ≤ (down s f).card := by
  unfold odds
  refine ⟨sum_nonneg (fun _ _ => by omega),?_⟩
  exact (sum_le_sum (g := fun _ => (1:ℤ)) (fun _ _ => by omega)).trans (by
    rw [sum_const,nsmul_eq_mul,mul_one])

theorem take_value {v k : ℤ} (lo : 0 ≤ k) (hi : k ≤ count s f v) :
    ∃ u ⊆ s, (u.card:ℤ) = k ∧ ∀ i ∈ u, f i = v := by
  unfold count at hi
  obtain ⟨u,us,num⟩ := exists_subset_card_eq
    (show k.toNat ≤ (s.filter (fun i => f i = v)).card by omega)
  exact ⟨u,us.trans (filter_subset _ _),by omega,fun i hi => (mem_filter.mp (us hi)).2⟩

namespace Data

variable (h : Data f s)
include h

theorem sub (ts : t ⊆ s) (z : ∑ i ∈ t, f i = 0) : Data f t :=
  ⟨fun _ hi => h.nz _ (ts hi),fun _ hi => h.lim _ (ts hi),z⟩

theorem sizes :
    ((up s f).card:ℤ) = count s f 1 + count s f 2 ∧
    weight s f = count s f 1 + 2*count s f 2 := by
  have part : ((up s f).card:ℤ) = ∑ i ∈ s, if 0 < f i then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,up]
  rw [part,weight,up,sum_filter,count_sum,count_sum,← sum_add_distrib,
    mul_sum,← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro i hi <;>
    have := h.lim i hi <;> split_ifs <;> omega

theorem negative : (∑ i ∈ down s f, -f i) = weight s f := by
  have z := h.zero
  rw [signed_parts h.nz f] at z
  rw [sum_neg_distrib,weight]
  omega

theorem left_after (hj : j ∈ down s f) :
    odds s f - (-f j) % 2 ≤ weight s f - (-f j) := by
  rw [odds,← h.negative,← sum_erase_eq_sub hj,← sum_erase_eq_sub hj]
  apply sum_le_sum
  intro i hi
  have := (mem_filter.mp (mem_of_mem_erase hi)).2
  omega

theorem at_most_two (a : Atom f s) : (down s f).card ≤ 2 := by
  let low := ∑ i ∈ s, |f i|
  have lim (i : ι) (hi : i ∈ s) : -low ≤ f i ∧ f i ≤ 2 := by
    have le : |f i| ≤ low := single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hi
    exact ⟨(neg_le.mpr ((neg_le_abs _).trans le)),h.lim i hi⟩
  obtain ⟨_,_,_,_,nx,xp,_⟩ := sign_bounds a h.nz lim
  omega

end Data

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

theorem unique_down (h : Data f s) (eq : down s f = {j}) : Atom f s := by
  have hj : j ∈ down s f := eq.symm ▸ mem_singleton_self _
  refine ⟨⟨j,(mem_filter.mp hj).1⟩,h.zero,?_⟩
  have use (u : Finset ι) (us : u ⊆ s) (ne : u.Nonempty) (z : ∑ i ∈ u, f i = 0) :
      j ∈ u := by
    obtain ⟨i,hi⟩ := negative_mem (h.sub us z).nz ne z
    have is' : i ∈ down s f := filter_subset_filter _ us hi
    rw [eq,mem_singleton] at is'
    exact is' ▸ (mem_filter.mp hi).1
  intro t ts live zero
  refine Subset.antisymm ts ?_
  by_contra no
  have miss := use _ sdiff_subset (sdiff_nonempty.mpr no) (remove_zero ts h.zero zero)
  exact (mem_sdiff.mp miss).2 (use t ts live zero)

theorem Data.take_single (h : Data f s) (hj : j ∈ down s f) {l k : ℤ}
    (one : 0 ≤ l ∧ l ≤ count s f 1) (two : 0 ≤ k ∧ k ≤ count s f 2)
    (amount : l+2*k = -f j) :
    ∃ t ⊆ s, Atom f t ∧ down t f = {j} ∧ count t f 1 = l ∧ count t f 2 = k := by
  obtain ⟨x,xs,xn,xv⟩ := take_value one.1 one.2
  obtain ⟨y,ys,yn,yv⟩ := take_value two.1 two.2
  obtain ⟨js,neg⟩ := mem_filter.mp hj
  have xy : Disjoint x y := disjoint_left.mpr fun i ix iy => by
    have := xv i ix; have := yv i iy; omega
  have pos (i : ι) (hi : i ∈ x ∪ y) : 0 < f i := by
    rcases mem_union.mp hi with l|r
    · rw [xv _ l]; decide
    rw [yv _ r]; decide
  have out : j ∉ x ∪ y := fun m => neg.not_ge (pos _ m).le
  let t := insert j (x ∪ y)
  have sub : t ⊆ s := insert_subset js (union_subset xs ys)
  have down' : down t f = {j} := by
    ext i
    rw [down,mem_filter,mem_singleton]
    refine ⟨fun e => (mem_insert.mp e.1).resolve_right (fun m => e.2.not_ge (pos i m).le),?_⟩
    rintro rfl
    exact ⟨mem_insert_self ..,neg⟩
  have up' : up t f = x ∪ y := by
    ext i
    rw [up,mem_filter]
    refine ⟨fun e => (mem_insert.mp e.1).resolve_left ?_,fun m => ⟨mem_insert_of_mem m,pos i m⟩⟩
    rintro rfl
    exact neg.not_ge e.2.le
  have w : weight t f = l+2*k := by
    rw [weight,up',sum_union xy,sum_eq_card_nsmul xv,sum_eq_card_nsmul yv,
      nsmul_eq_mul,nsmul_eq_mul,xn,yn]
    ring
  have z : (∑ i ∈ t, f i) = 0 := by
    unfold t
    rw [sum_insert out,sum_union xy,sum_eq_card_nsmul xv,sum_eq_card_nsmul yv,
      nsmul_eq_mul,nsmul_eq_mul,xn,yn]
    omega
  have small := h.sub sub z
  obtain ⟨a,b⟩ := small.sizes
  rw [up',card_union_of_disjoint xy] at a
  exact ⟨t,sub,unique_down small down',down',by omega,by omega⟩

theorem Data.take_least (h : Data f s) (hj : j ∈ down s f)
    (fit : (-f j) % 2 ≤ count s f 1) :
    ∃ t ⊆ s, Atom f t ∧ down t f = {j} ∧
    count t f 1 = max ((-f j) % 2) (-f j-2*count s f 2) := by
  let k := min ((-f j)/2) (count s f 2)
  let l := max ((-f j) % 2) (-f j-2*count s f 2)
  have neg := (mem_filter.mp hj).2
  have w := h.sizes.2
  have lim : -f j ≤ weight s f := by
    rw [← h.negative]
    exact single_le_sum (f := fun i => -f i)
      (fun _ hi => (neg_nonneg.mpr (mem_filter.mp hi).2.le)) hj
  have := count_nonneg s f 2
  obtain ⟨t,sub,a,one,c,_⟩ := h.take_single (k := k) (l := l) hj
    (by unfold l; omega) (by unfold k; omega) (by unfold k l; omega)
  exact ⟨t,sub,a,one,c⟩

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

def score (s : Finset ι) (f : ι → ℤ) : ℤ :=
  2*((down s f).card:ℤ)-max 0 (odds s f - count s f 1)

theorem subset_counts (ts : t ⊆ s) (f : ι → ℤ) (v : ℤ) :
    ((down (s \ t) f).card:ℤ) + (down t f).card = (down s f).card ∧
    odds (s \ t) f + odds t f = odds s f ∧
    count (s \ t) f v + count t f v = count s f v := by
  simp only [down_sum,count_sum,odds]
  simp only [down,sum_filter,and_self,sum_sdiff ts]

theorem packet_sizes (b : Packets f s B) (v : ℤ) :
    (∑ t ∈ B, ((down t f).card:ℤ)) = (down s f).card ∧
    (∑ t ∈ B, odds t f) = odds s f ∧ (∑ t ∈ B, count t f v) = count s f v := by
  simp only [down_sum,count_sum,odds]
  simp only [down,sum_filter,and_self,b.sum]

theorem Data.few (h : Data f s) (b : Packets f s B) : ((down s f).card:ℤ) ≤ 2*B.card := by
  rw [← (packet_sizes b 1).1]
  have bd (t : Finset ι) (ht : t ∈ B) : ((down t f).card:ℤ) ≤ 2 := by
    have a := b.small _ ht
    have := (h.sub (b.sub ht) a.zero).at_most_two a
    omega
  exact (sum_le_sum bd).trans (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem Data.single_drop (h : Data f s) (sub : t ⊆ s)
    (only : down t f = {j}) (one : count t f 1 = max ((-f j) % 2) (-f j-2*count s f 2)) :
    score s f = 2+score (s \ t) f := by
  have hj : j ∈ down s f :=
    filter_subset_filter _ sub (show j ∈ down t f by rw [only]; exact mem_singleton_self _)
  have rem := h.left_after hj
  have mass := h.sizes.2
  obtain ⟨n,o,x⟩ := subset_counts sub f 1
  have odd : odds t f = (-f j) % 2 := by rw [odds,only,sum_singleton]
  rw [only,card_singleton] at n
  unfold score
  omega

theorem Data.many (h : Data f s) : ∃ B, Packets f s B ∧ score s f ≤ 2*B.card := by
  induction e : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases ok : ∃ j ∈ down s f, (-f j) % 2 ≤ count s f 1
    · obtain ⟨j,hj,fit⟩ := ok
      obtain ⟨t,sub,a,only,one⟩ := h.take_least hj fit
      have h' := h.sub sdiff_subset (remove_zero sub h.zero a.zero)
      obtain ⟨B,b,le⟩ := ih _ ((smaller sub a.nonempty).trans_eq e) h' rfl
      have miss : t ∉ B := by
        intro ht
        obtain ⟨i,hi⟩ := a.nonempty
        exact (mem_sdiff.mp (b.sub ht hi)).2 hi
      refine ⟨insert t B,⟨?_,?_,?_⟩,?_⟩
      · rw [biUnion_insert,b.cover,id_eq,union_comm,sdiff_union_of_subset sub]
      · intro u hu v hv d
        rcases mem_insert.mp hu with rfl|x <;> rcases mem_insert.mp hv with rfl|y
        · exact (d rfl).elim
        · exact disjoint_of_subset_right (b.sub y) disjoint_sdiff
        · exact disjoint_of_subset_left (b.sub x) sdiff_disjoint
        · exact b.separate x y d
      · intro u hu
        rcases mem_insert.mp hu with rfl|hu
        · exact a
        exact b.small u hu
      rw [card_insert_of_notMem miss,h.single_drop sub only one]
      omega
    obtain ⟨B,b⟩ := packets h.zero
    refine ⟨_,b,?_⟩
    push Not at ok
    have nonneg := count_nonneg s f 1
    have few := h.few b
    rcases (down s f).eq_empty_or_nonempty with empty|⟨j,hj⟩
    · unfold score; rw [empty,card_empty]; omega
    have eq : odds s f = ((down s f).card:ℤ) := by
      rw [odds,sum_eq_card_nsmul (b := (1:ℤ)) (by intro i hi; have := ok i hi; omega),
        nsmul_eq_mul,mul_one]
    have := ok j hj
    unfold score; omega

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

theorem Data.one_cost (h : Data f s) (a : Atom f s) :
    2 ≤ 2*((down s f).card:ℤ) ∧
    2 ≤ 2*((down s f).card:ℤ) - odds s f + count s f 1 := by
  have pos := card_pos.mpr (a.both h.nz).2
  have odd := (odds_bounds s f).2
  have one := count_nonneg s f 1
  by_cases sm : (down s f).card = 1
  · obtain ⟨j,eq⟩ := card_eq_one.mp sm
    have parity : odds s f = (-f j) % 2 := by rw [odds,eq,sum_singleton]
    have cost := h.negative
    rw [eq,sum_singleton] at cost
    have := h.sizes.2
    omega
  omega

theorem Data.bound (h : Data f s) (b : Packets f s B) : 2*(B.card:ℤ) ≤ score s f := by
  have piece (t : Finset ι) (ht : t ∈ B) :=
    (h.sub (b.sub ht) (b.small _ ht).zero).one_cost (b.small _ ht)
  obtain ⟨n,o,x⟩ := packet_sizes b 1
  have pos := sum_le_sum (s := B) (fun t ht => (piece t ht).1)
  have other := sum_le_sum (s := B) (fun t ht => (piece t ht).2)
  rw [sum_const,nsmul_eq_mul,← mul_sum,n] at pos
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,n,o,x] at other
  unfold score; omega

theorem Data.max_parts (h : Data f s) :
    ∃ B, Packets f s B ∧ 2*(B.card:ℤ) = score s f ∧
      ∀ C, Packets f s C → C.card ≤ B.card := by
  obtain ⟨B,b,le⟩ := h.many
  exact ⟨B,b,le_antisymm (h.bound b) le,fun C g => by have := h.bound g; omega⟩

theorem Data.cap {H : Type*} [AddCommGroup H] {q : ι → H} {d : ℕ}
    (h : Data f s) (a : Atom (fun i => (f i,q i)) s)
    (cap : ∀ (B : Finset (Finset ι)) (u : Finset ι → H), Atom u B → B.card ≤ d) :
    score s f ≤ 2*(d:ℤ) ∧ (down s f).card ≤ 2*d := by
  obtain ⟨B,b,le⟩ := h.many
  have := cap _ _ (b.labels a)
  have := h.few b
  omega

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

abbrev Klein := Fin 2 → ZMod 2

theorem twice (x : Klein) : x+x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

theorem klein_card : Fintype.card Klein = 4 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  decide

theorem klein_ceiling (I : Type*) : PacketSum.Ceiling (ZMod 2) I Klein 3 := by
  have k : PacketSum.length 2 (fun _ : Fin 2 => 1) = 3 := by simp [PacketSum.length]
  have w := PacketSum.ceiling I 2 (fun _ : Fin 2 => 1)
  rw [k] at w
  exact w

theorem five (w : ι → Klein) (A : Klein) (size : 5 ≤ s.card) :
    ∃ t ⊆ s, (t.card = 2 ∧ (∑ i ∈ t, w i) = A) ∨
      (t.card = 4 ∧ (∑ i ∈ t, w i) = 0) := by
  by_cases yes : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ w i + w j = A
  · obtain ⟨i,hi,j,hj,ne,e⟩ := yes
    exact ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hj),
      Or.inl ⟨card_pair ne,(sum_pair ne).trans e⟩⟩
  push Not at yes
  obtain ⟨a,ha,b,hb,ab,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := univ) (f := w) (by rw [card_univ,klein_card]; omega) (fun _ _ => mem_univ _)
  have non : A ≠ 0 := by
    intro z
    apply yes a ha b hb ab
    rw [eq,twice,z]
  let u := s \ {a,b}
  have sub : ({a,b} : Finset ι) ⊆ s := insert_subset ha (singleton_subset_iff.mpr hb)
  have large : 3 ≤ u.card := by
    have k := card_sdiff_add_card_eq_card sub
    rw [card_pair ab] at k
    unfold u; omega
  have limit : (u.image w).card < u.card := by
    let v := u.image w
    let f : Klein → Klein := fun x => x+A
    have sep : Disjoint v (v.image f) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,ze⟩ := mem_image.mp hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have hit : w i + w j = A := by
        rw [← ze]
        unfold f
        rw [add_right_comm,twice,zero_add]
      by_cases ne : i = j
      · rw [ne,twice] at hit
        exact non hit.symm
      exact yes i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 ne hit
    have lim := card_le_univ (v ∪ v.image f)
    have inj : Function.Injective f := fun _ _ e => add_right_cancel e
    rw [card_union_of_disjoint sep,card_image_of_injective _ inj,klein_card] at lim
    change v.card < u.card
    omega
  obtain ⟨c,hc,d,hd,cd,ec⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := w) limit (fun i hi => mem_image_of_mem _ hi)
  have sub' : ({c,d} : Finset ι) ⊆ u := insert_subset hc (singleton_subset_iff.mpr hd)
  have dis : Disjoint ({a,b} : Finset ι) {c,d} := disjoint_of_subset_right sub' disjoint_sdiff
  refine ⟨{a,b} ∪ {c,d},union_subset sub (sub'.trans sdiff_subset),Or.inr ⟨?_,?_⟩⟩
  · rw [card_union_of_disjoint dis,card_pair ab,card_pair cd]
  rw [sum_union dis,sum_pair ab,sum_pair cd,eq,ec,twice,twice,zero_add]

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

open QuotaPair.SmallStep

abbrev Three := Fin 3 → ZMod 2

def parity : ℤ × Klein →+ Three where
  toFun z := Fin.cases (motive := fun _ => ZMod 2) (z.1 : ZMod 2) z.2
  map_zero' := by
    funext i
    cases i using Fin.cases <;> simp
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp

theorem zero_parity {z : ℤ × Klein} : parity z = 0 ↔ 2 ∣ z.1 ∧ z.2 = 0 := by
  constructor
  · intro h
    have even : (z.1 : ZMod 2) = 0 := congrFun h 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at even
    exact ⟨by simpa using even,funext (fun i => by simpa [parity] using congrFun h i.succ)⟩
  rintro ⟨h,y⟩
  have even : (z.1 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h)
  funext i
  cases i using Fin.cases <;> simp [parity,even,y]

def shrink (v : Three) (i : Fin 3) : Three →+ Klein where
  toFun z j := z (i.succAbove j)-z i*v (i.succAbove j)
  map_zero' := by ext; simp
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,add_mul]
    abel

theorem shrink_zero (v : Three) (i : Fin 3) (unit : v i = 1) (z : Three) :
    shrink v i z = 0 ↔ ∃ k : ℤ, z = k • v := by
  constructor
  · intro h
    refine ⟨((z i).val:ℤ),?_⟩
    funext j
    rw [Pi.smul_apply,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    by_cases same : j = i
    · rw [same,unit,mul_one]
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq same
    exact sub_eq_zero.mp (congrFun h t)
  rintro ⟨k,rfl⟩
  rw [map_zsmul,show shrink v i v = 0 by ext j; simp [shrink,unit],smul_zero]

theorem cap_three : Cap Three 4 := by
  have e : PacketSum.length 2 (fun _ : Fin 3 => 1) = 4 := by simp [PacketSum.length]
  have h := PacketSum.cap 2 (fun _ : Fin 3 => 1)
  rw [e] at h
  exact h

theorem cap_two : Cap Klein 3 :=
  fun α _ _ a => (klein_ceiling α).bound (by decide) a

theorem zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have z := x.val_lt
  by_cases e : x.val = 0
  · exact Or.inl (ZMod.val_injective _ (by simpa using e))
  exact Or.inr (ZMod.val_injective _ (by rw [ZMod.val_one]; omega))

theorem coordinate {v : Three} (ne : v ≠ 0) : ∃ i, v i = 1 := by
  by_contra! no
  exact ne (funext fun i => (zero_or_one (v i)).resolve_right (no i))

theorem pair_or_single {ι : Type} {s : Finset ι} (f : ι → Klein) (many : 4 ≤ s.card) :
    ∃ t ⊆ s, t.Nonempty ∧ (∑ i ∈ t, f i) = 0 ∧ t.card ≤ 2 := by
  by_cases hit : ∃ i ∈ s, f i = 0
  · obtain ⟨i,hi,e⟩ := hit
    exact ⟨{i},singleton_subset_iff.mpr hi,singleton_nonempty _,by simpa using e,by simp⟩
  have map : Set.MapsTo f s ((univ : Finset Klein).erase 0) :=
    fun i hi => mem_erase.mpr ⟨fun e => hit ⟨i,hi,e⟩,mem_univ _⟩
  have small : ((univ : Finset Klein).erase 0).card < s.card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,klein_card]
    omega
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small map
  exact ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hj),insert_nonempty ..,
    by rw [sum_pair ne,eq,twice],by simp [ne]⟩

theorem short_two : Finds Klein 2 3 :=
  fun _ _ f h => pair_or_single f (by omega)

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

open QuotaPair.SmallStep

abbrev Space := ℤ × Klein

def double : Space := (2,0)

theorem mul_double (k : ℤ) : k • double = (2*k,0) := by
  rw [double,Prod.smul_mk,smul_zero,zsmul_eq_mul,Int.cast_id,mul_comm]

theorem parity_null {z : Space} : parity z = 0 ↔ ∃ k : ℤ, z = k • double := by
  rw [zero_parity]
  constructor
  · rintro ⟨⟨k,e⟩,y⟩
    exact ⟨k,by rw [mul_double]; exact Prod.ext e y⟩
  rintro ⟨k,rfl⟩
  rw [mul_double]
  exact ⟨⟨k,rfl⟩,rfl⟩

theorem relation (g : Space) : g.1 • double = (2:ℤ) • g := by
  rw [mul_double,two_smul]
  apply Prod.ext
  · exact two_mul g.1
  exact (twice g.2).symm

theorem cyclic_lift {Q : Type} [AddCommGroup Q] {x : Q} {n : ℕ} (zero : (n:ℤ) • x = 0) :
    ∃ l : ZMod n →+ Q, ∀ k : ℤ, l k = k • x := by
  let f : ℤ →+ Q := ⟨⟨fun k => k • x,zero_smul ℤ x⟩,fun i j => add_smul i j x⟩
  exact ⟨ZMod.lift n ⟨f,zero⟩,fun k => congrFun (ZMod.lift_comp_coe n ⟨f,zero⟩) k⟩

variable {g : Space} {Q : Type} [AddCommGroup Q] {π : Space →+ Q}

theorem Axis.double_zero (a : Axis (step Klein) g π) :
    (g.1.toNat:ℤ) • π double = 0 := by
  have pos : 0 < g.1 := a.pos
  rw [Int.toNat_of_nonneg pos.le,← map_zsmul,relation,map_zsmul,a.vanish,smul_zero]

theorem Axis.collapse (a : Axis (step Klein) g π) (ne : parity g ≠ 0) :
    ∃ φ : Space →+ Klein, φ g = 0 ∧ φ double = 0 ∧
      ∀ z, φ z = 0 → ∃ k : ℤ, π z = k • π double := by
  obtain ⟨i,unit⟩ := coordinate ne
  let φ := (shrink (parity g) i).comp parity
  have ok (z : Space) : φ z = 0 ↔ ∃ j : ℤ, parity z = j • parity g :=
    shrink_zero _ _ unit _
  refine ⟨φ,(ok _).mpr ⟨1,by rw [one_zsmul]⟩,(ok _).mpr ⟨0,?_⟩,?_⟩
  · rw [zero_smul]
    exact parity_null.mpr ⟨1,(one_zsmul _).symm⟩
  intro z hz
  obtain ⟨j,e⟩ := (ok z).mp hz
  have zero : parity (z-j • g) = 0 := by rw [map_sub,map_zsmul,e,sub_self]
  obtain ⟨k,v⟩ := parity_null.mp zero
  exact ⟨k,by rw [← a.shift z j,v,map_zsmul]⟩

theorem Axis.degenerate (a : Axis (step Klein) g π) (z : parity g = 0) :
    ∃ n : ℕ, 0 < n ∧ g.1.toNat = 2*n ∧ (n:ℤ) • π double = 0 := by
  obtain ⟨k,e⟩ := parity_null.mp z
  have val : g.1 = 2*k := by rw [e,mul_double]
  have pos : 0 < g.1 := a.pos
  refine ⟨k.toNat,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega),← map_zsmul,← e,a.vanish]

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

open QuotaPair.SmallStep

variable {ι Q : Type} [AddCommGroup Q] {g : Space} {π : Space →+ Q}

theorem Axis.shorter (a : Axis (step Klein) g π) (onto : Function.Surjective π)
    (zero : parity g = 0) : Cap Q (2*g.1.toNat) := by
  obtain ⟨n,hn,size,null⟩ := a.degenerate zero
  have nz : NeZero n := ⟨hn.ne'⟩
  obtain ⟨lift,eval⟩ := cyclic_lift null
  have factor (z : Space) (hz : parity z = 0) : ∃ k, lift k = π z := by
    obtain ⟨k,e⟩ := parity_null.mp hz
    exact ⟨(k : ZMod n),by rw [eval,e,map_zsmul]⟩
  have bound := descent π onto parity lift factor cap_three (standard cap_three) (cyclic_cap n)
  rwa [show 4+(n-1)*4 = 2*g.1.toNat by omega] at bound

theorem Axis.klein (a : Axis (step Klein) g π) (onto : Function.Surjective π) :
    Cap Q (2*g.1.toNat+1) := by
  by_cases zero : parity g = 0
  · exact fun α s f h => Nat.le_succ_of_le (a.shorter onto zero α s f h)
  have pos : 0 < g.1 := a.pos
  have nz : NeZero g.1.toNat := ⟨by omega⟩
  obtain ⟨φ,_,_,cover⟩ := a.collapse zero
  obtain ⟨lift,eval⟩ := cyclic_lift a.double_zero
  have factor (z : Space) (hz : φ z = 0) : ∃ k, lift k = π z := by
    obtain ⟨k,e⟩ := cover _ hz
    exact ⟨(k : ZMod g.1.toNat),by rw [eval,e]⟩
  have bound := descent π onto φ lift factor cap_two short_two (cyclic_cap g.1.toNat)
  rwa [show 3+(g.1.toNat-1)*2 = 2*g.1.toNat+1 by omega] at bound

def twoLength (p : ℕ) := 2*p+1

theorem two_mono : Monotone twoLength := by
  intro m n h
  unfold twoLength
  omega

theorem two_bounds : Bounds Klein twoLength :=
  fun g pos => (line pos).klein (surject g)

def twoThreshold (p : ℕ) := threshold p 4 (3*(p:ℤ)) twoLength

variable {f : ι → Space} {A B : Finset ι} {p : ℕ} {r P : ℤ}

theorem Data.two (e : Data f (step Klein) A B p r P) (big : twoThreshold p < P)
    (top : 2*(p:ℤ)*r+p-1 < P) :
    ∃ g : Space, g.1 = p ∧ parity g ≠ 0 ∧ (∀ i ∈ A, f i = g) ∧ B.card = 2*p+1 ∧
      Atom (fun i => project g (f i)) B := by
  have limit : threshold p (Fintype.card Klein) (((3:ℕ):ℤ) * p) twoLength < P := by
    rw [klein_card]
    exact big
  have far : ((twoLength p:ℤ)-1)*r+p-1 < P := by
    unfold twoLength
    push_cast
    simpa using top
  obtain ⟨g,pos,_,num,len,_,same,atom⟩ := e.shape cap_two two_mono two_bounds limit far
  unfold twoLength at num len
  refine ⟨g,by omega,?_,same,num,atom⟩
  intro zero
  have := (line pos).shorter (surject g) zero ι B _ atom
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

variable {ι H : Type} [AddCommGroup H] [Fintype H]
variable {s : Finset ι} {f : ι → H} {i : ι}

theorem fixed_free (free : Avoids f s) (long : Fintype.card H ≤ s.card+1) (hi : i ∈ s) :
    f i = -(∑ j ∈ s, f j) := by
  have er := card_erase_add_one hi
  refine missing_one (s := s.erase i) (z := f)
    (fun t sub ne => free t (sub.trans (erase_subset _ _)) ne) (by omega) ?_ ?_
  · intro t sub eq
    have out : i ∉ t := fun h => notMem_erase _ _ (sub h)
    exact free (insert i t) (insert_subset hi (sub.trans (erase_subset _ _))) (insert_nonempty ..)
      (by rw [sum_insert out,eq,add_neg_cancel])
  intro t sub eq
  rw [neg_neg] at eq
  have add := sum_sdiff (f := f) (sub.trans (erase_subset _ _))
  rw [eq] at add
  exact free (s \ t) sdiff_subset ⟨i,mem_sdiff.mpr ⟨hi,fun h => notMem_erase _ _ (sub h)⟩⟩
    (add_right_cancel (add.trans (zero_add _).symm))

theorem generates (free : Avoids f s) (long : Fintype.card H ≤ s.card+1)
    (hi : i ∈ s) (z : H) : ∃ k : ℤ, k • f i = z := by
  obtain ⟨R,num,all⟩ := distinct_sums free
  have full := eq_of_subset_of_card_le (subset_univ R) (by rw [card_univ,num]; exact long)
  obtain ⟨t,ts,e⟩ := all z (by rw [full]; exact mem_univ z)
  refine ⟨t.card,?_⟩
  have same (j : ι) (hj : j ∈ t) : f j = f i :=
    (fixed_free free long (ts hj)).trans (fixed_free free long hi).symm
  rwa [sum_eq_card_nsmul same,← natCast_zsmul] at e

theorem generates_missing (free : Avoids f s) (long : Fintype.card H ≤ s.card+2)
    (out : i ∉ s) {x : H} (no : ∀ t ⊆ s, (∑ j ∈ t, f j) ≠ -x) (z : H) :
    ∃ k : ℤ, k • x = z := by
  let a : ι → H := fun j => if j = i then x else f j
  have at_i : a i = x := by simp [a]
  have part (t : Finset ι) (inside : t ⊆ s) : (∑ j ∈ t, a j) = ∑ j ∈ t, f j := by
    apply sum_congr rfl
    intro j hj
    simp [a,show j ≠ i from fun eq => out (eq ▸ inside hj)]
  have full : Avoids a (insert i s) := by
    intro t sub live zero
    by_cases hit : i ∈ t
    · have incl : t.erase i ⊆ s := by
        intro j hj
        obtain ⟨ne,jt⟩ := mem_erase.mp hj
        exact (mem_insert.mp (sub jt)).resolve_left ne
      rw [← sum_erase_add _ _ hit,at_i,part _ incl] at zero
      exact no _ incl (eq_neg_of_add_eq_zero_left zero)
    have inside : t ⊆ s := by
      intro j hj
      exact (mem_insert.mp (sub hj)).resolve_left (fun e => hit (e ▸ hj))
    exact free _ inside live ((part _ inside).symm.trans zero)
  rw [← at_i]
  exact generates full (by rw [card_insert_of_notMem out]; omega) (mem_insert_self ..) z

theorem residue_coprime {n : ℕ} {x : ℤ} (one : ∃ k : ℤ, k • (x : ZMod n) = 1) :
    IsCoprime x (n:ℤ) := by
  obtain ⟨k,e⟩ := one
  rw [zsmul_eq_mul,← Int.cast_mul,← Int.cast_one (R := ZMod n),
    ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  obtain ⟨c,eq⟩ := e
  exact ⟨k,c,by rw [mul_comm c,← eq]; ring⟩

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

open PacketSum QuotaPair.SmallStep

variable {ι Q H G : Type} [AddCommGroup Q] [AddCommGroup H] [AddCommGroup G]
variable {s t r : Finset ι} {B : Finset (Finset ι)}
variable {q : ι → Q} {f : ι → G} {z : Finset ι → H} {p : ℕ}

theorem collect (f : ι → Klein) (p : ℕ) (many : 2*p+1 ≤ s.card) :
    ∃ B, Blocks f s B ∧ B.card = p := by
  cases p with
  | zero => exact ⟨∅,⟨by simp,by simp,by simp,by simp⟩,card_empty⟩
  | succ n => exact grab cap_two short_two f (by omega)

theorem reaches_all [Fintype H] (free : Avoids z B) (many : Fintype.card H ≤ B.card+1)
    (x : H) : ∃ U ⊆ B, (∑ v ∈ U, z v) = x := by
  obtain ⟨R,num,hit⟩ := distinct_sums free
  have full := eq_of_subset_of_card_le (subset_univ R) (by rw [card_univ,num]; exact many)
  exact hit x (by rw [full]; exact mem_univ x)

structure Apart (q : ι → Q) (s t : Finset ι) (B : Finset (Finset ι))
    (lift : H →+ Q) (z : Finset ι → H) : Prop where
  free : Avoids z B
  out : ∅ ∉ B
  no : ∀ v ⊆ t, v.Nonempty → v ≠ t → ∀ x : H, lift x = ∑ i ∈ v, q i →
    ∀ D ⊆ B, (∑ u ∈ D, z u) ≠ -x
  sub : t ⊆ s

theorem Blocks.apart (h : Blocks f (s \ t) B) (atom : Atom q s) (ts : t ⊆ s)
    (live : t.Nonempty) (lift : H →+ Q) (eq : ∀ u ∈ B, lift (z u) = ∑ i ∈ u, q i) :
    Apart q s t B lift z := by
  have all (D : Finset (Finset ι)) (db : D ⊆ B) :
      D.biUnion id ⊆ s \ t ∧ lift (∑ u ∈ D, z u) = ∑ i ∈ D.biUnion id, q i := by
    have sep : (D : Set (Finset ι)).PairwiseDisjoint id :=
      Set.Pairwise.mono (coe_subset.mpr db) h.separate
    refine ⟨biUnion_subset.mpr (fun u hu => h.sub u (db hu)),?_⟩
    rw [sum_biUnion sep,map_sum]
    exact sum_congr rfl (fun u hu => eq _ (db hu))
  refine ⟨?_,fun mem => (h.live _ mem).ne_empty rfl,?_,ts⟩
  · rintro D db ⟨u,hu⟩ zero
    obtain ⟨sub,val⟩ := all D db
    have ne := (h.live _ (db hu)).mono (subset_biUnion_of_mem id hu)
    have full := atom.least _ (sub.trans sdiff_subset) ne (by rw [← val,zero,map_zero])
    obtain ⟨i,hi⟩ := live
    exact (mem_sdiff.mp (sub (full.symm ▸ ts hi))).2 hi
  intro v vt ne small x vx D db neg
  obtain ⟨sub,val⟩ := all D db
  have dis := disjoint_of_subset_right vt (disjoint_of_subset_left sub sdiff_disjoint)
  have full := atom.least (D.biUnion id ∪ v) (union_subset (sub.trans sdiff_subset) (vt.trans ts))
    (ne.mono subset_union_right) (by rw [sum_union dis,← val,neg,map_neg,vx,neg_add_cancel])
  apply small
  refine Subset.antisymm vt ?_
  intro i hi
  have where_i : i ∈ D.biUnion id ∪ v := full.symm ▸ ts hi
  exact (mem_union.mp where_i).resolve_left (fun hit => (mem_sdiff.mp (sub hit)).2 hi)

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

open PacketSum QuotaPair.SmallStep

variable {ι Q : Type} [AddCommGroup Q] {s t u v : Finset ι} {p : ℕ}
variable {q : ι → Q} {f : ι → Klein} {lift : ZMod p →+ Q}

structure Colors (q : ι → Q) (f : ι → Klein) (s : Finset ι) (p : ℕ)
    (lift : ZMod p →+ Q) : Prop where
  atom : Atom q s
  size : s.card = 2*p+1
  pos : 0 < p
  zero : (∑ i ∈ s, f i) = 0
  rep : ∀ u ⊆ s, (∑ i ∈ u, f i) = 0 → ∃ k, lift k = ∑ i ∈ u, q i

theorem Colors.reserve (h : Colors q f s p lift) (ts : t ⊆ s) (live : t.Nonempty)
    {k : ℕ} (many : 2*k+1 ≤ (s \ t).card) :
    ∃ B, ∃ z : Finset ι → ZMod p, Apart q s t B lift z ∧ B.card = k := by
  obtain ⟨B,b,size⟩ := collect f k many
  have all (u : Finset ι) : ∃ x, u ∈ B → lift x = ∑ i ∈ u, q i := by
    by_cases ub : u ∈ B
    · obtain ⟨x,e⟩ := h.rep u ((b.sub u ub).trans sdiff_subset) (b.zero u ub)
      exact ⟨x,fun _ => e⟩
    exact ⟨0,fun mem => (ub mem).elim⟩
  choose z ez using all
  exact ⟨B,z,b.apart h.atom ts live lift ez,size⟩

theorem Colors.nonzero (h : Colors q f s p lift) (i : ι) (hi : i ∈ s) : f i ≠ 0 := by
  intro zero
  have num := h.size
  have pos := h.pos
  have nz : NeZero p := ⟨pos.ne'⟩
  have := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by omega)
  obtain ⟨ne,js⟩ := mem_erase.mp hj
  have sub : ({i,j} : Finset ι) ⊆ s := insert_subset hi (singleton_subset_iff.mpr js)
  have many : 2*(p-1)+1 ≤ (s \ {i,j}).card := by
    rw [card_sdiff_of_subset sub,card_pair ne.symm]
    omega
  obtain ⟨B,z,apart,size⟩ := h.reserve sub (insert_nonempty ..) many
  obtain ⟨x,eq⟩ := h.rep {i} (singleton_subset_iff.mpr hi) (by rw [sum_singleton,zero])
  obtain ⟨D,db,e⟩ := reaches_all apart.free (by rw [ZMod.card]; omega) (-x)
  have off : ({i} : Finset ι) ≠ {i,j} := fun same => ne (mem_singleton.mp
    (show j ∈ ({i} : Finset ι) by rw [same]; simp))
  exact apart.no {i} (singleton_subset_iff.mpr (mem_insert_self ..)) (singleton_nonempty _)
    off x eq D db e

theorem Colors.swap (h : Colors q f s p lift) (ts : t ⊆ s)
    (size : t.card = 3) (hp : 2 ≤ p)
    (ut : u ⊆ t) (us : u.card = 2) (zu : (∑ i ∈ u, f i) = 0)
    (vt : v ⊆ t) (vs : v.card = 2) (zv : (∑ i ∈ v, f i) = 0) :
    (∑ i ∈ u, q i) = ∑ i ∈ v, q i := by
  have nz : NeZero p := ⟨by omega⟩
  have many : 2*(p-2)+1 ≤ (s \ t).card := by
    rw [card_sdiff_of_subset ts,h.size,size]
    omega
  obtain ⟨B,z,apart,card⟩ := h.reserve ts (card_pos.mp (by omega)) many
  obtain ⟨x,ex⟩ := h.rep _ (ut.trans ts) zu
  obtain ⟨y,ey⟩ := h.rep _ (vt.trans ts) zv
  have same := missing_one apart.free (by rw [ZMod.card]; omega)
    (apart.no u ut (card_pos.mp (by omega)) (by rintro rfl; omega) x ex)
    (apart.no v vt (card_pos.mp (by omega)) (by rintro rfl; omega) y ey)
  rw [← ex,← ey,same]

theorem Colors.generator (h : Colors q f s p lift) (ts : t ⊆ s)
    (size : t.card = 3) (hp : 2 ≤ p)
    (ut : u ⊆ t) (us : u.card = 2) {b : ℤ}
    (val : lift (b : ZMod p) = ∑ i ∈ u, q i) : IsCoprime b (p:ℤ) := by
  have nz : NeZero p := ⟨by omega⟩
  have many : 2*(p-2)+1 ≤ (s \ t).card := by
    rw [card_sdiff_of_subset ts,h.size,size]
    omega
  obtain ⟨B,z,apart,card⟩ := h.reserve ts (card_pos.mp (by omega)) many
  exact residue_coprime (generates_missing apart.free (by rw [ZMod.card]; omega) apart.out
    (apart.no u ut (card_pos.mp (by omega)) (by rintro rfl; omega) _ val) 1)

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

open QuotaPair.SmallStep

def determinant (v : Klein) : Klein →+ ZMod 2 where
  toFun z := v 0*z 1-v 1*z 0
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,mul_add]; abel

theorem det_one : ∀ v z : Klein, v ≠ 0 → z ≠ 0 → z ≠ v → determinant v z = 1 := by
  decide

variable {ι Q : Type} [AddCommGroup Q] {s : Finset ι} {p : ℕ}
variable {q : ι → Q} {f : ι → Klein} {lift : ZMod p →+ Q} {i j : ι}

theorem Colors.third (h : Colors q f s p lift) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) (eq : f i = f j) :
    ∃ k ∈ s, k ≠ i ∧ k ≠ j ∧ f k = f i := by
  by_contra! no
  let u := s \ {i,j}
  have sub : ({i,j} : Finset ι) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have size := card_sdiff_add_card_eq_card sub
  rw [card_pair ne,h.size] at size
  have zero : (∑ k ∈ u, f k) = 0 :=
    remove_zero sub h.zero (by rw [sum_pair ne,eq,twice])
  have all (k : ι) (hk : k ∈ u) : determinant (f i) (f k) = 1 := by
    obtain ⟨ks,out⟩ := mem_sdiff.mp hk
    simp only [mem_insert,mem_singleton,not_or] at out
    exact det_one _ _ (h.nonzero i hi) (h.nonzero k ks) (no k ks out.1 out.2)
  have eval := congrArg (determinant (f i)) zero
  rw [map_sum,map_zero,sum_eq_card_nsmul all,nsmul_eq_mul,mul_one,
    ZMod.natCast_eq_zero_iff] at eval
  dsimp only [u] at eval
  omega

theorem Colors.coprime (h : Colors q f s p lift) (hp : 2 ≤ p)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (eq : f i = f j)
    {b : ℤ} (value : lift (b : ZMod p) = q i+q i) : IsCoprime b (p:ℤ) := by
  obtain ⟨k,hk,ki,kj,ek⟩ := h.third hi hj ne eq
  let t : Finset ι := {k,i,j}
  have ts : t ⊆ s := insert_subset hk (insert_subset hi (singleton_subset_iff.mpr hj))
  have size : t.card = 3 := by simp [t,ki,kj,ne]
  have a : ({k,i} : Finset ι) ⊆ t := by simp [t]
  have b' : ({k,j} : Finset ι) ⊆ t := by simp [t]
  have same := h.swap ts size hp a (card_pair ki) (by rw [sum_pair ki,ek,twice])
    b' (card_pair kj) (by rw [sum_pair kj,ek,eq,twice])
  rw [sum_pair ki,sum_pair kj] at same
  have e := add_left_cancel same
  apply h.generator ts size hp (show ({i,j} : Finset ι) ⊆ t from subset_insert _ _)
    (card_pair ne)
  rw [value,sum_pair ne,e]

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

open QuotaPair.SmallStep

variable {ι Q : Type} [AddCommGroup Q] {s : Finset ι} {p : ℕ}
variable {q : ι → Q} {f : ι → Klein} {lift : ZMod p →+ Q}

theorem Colors.two_bad (h : Colors q f s p lift) (hp : 2 ≤ p)
    (b : ι → ℤ) (value : ∀ i ∈ s, lift (b i : ZMod p) = q i+q i) :
    ∃ T ⊆ s, T.card ≤ 2 ∧ ∀ i ∈ s \ T, IsCoprime (b i) (p:ℤ) := by
  let T := s.filter (fun i => ¬IsCoprime (b i) (p:ℤ))
  have sub : T ⊆ s := filter_subset _ _
  have avoid (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ s) (same : f i = f j) : i = j := by
    by_contra ne
    exact (mem_filter.mp hi).2 (h.coprime hp (sub hi) hj ne same (value i (sub hi)))
  have inj : Set.InjOn f T := fun i hi j hj eq => avoid i hi j (sub hj) eq
  let V := (univ : Finset Klein).erase 0
  have card : V.card = 3 := by
    unfold V
    rw [card_erase_of_mem (mem_univ _),card_univ,klein_card]
  have map : Set.MapsTo f s V := fun i hi => mem_erase.mpr ⟨h.nonzero i hi,mem_univ _⟩
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show V.card < s.card by rw [card,h.size]; omega) map
  have out : f i ∉ T.image f := by
    intro hit
    obtain ⟨k,hk,e⟩ := mem_image.mp hit
    exact ne ((avoid k hk i hi e).symm.trans (avoid k hk j hj (e.trans eq)))
  have inc : insert (f i) (T.image f) ⊆ V :=
    insert_subset (map hi) (image_subset_iff.mpr (fun _ ht => map (sub ht)))
  have num := card_le_card inc
  rw [card_insert_of_notMem out,card_image_of_injOn inj,card] at num
  refine ⟨T,sub,by omega,?_⟩
  intro k hk
  obtain ⟨ks,no⟩ := mem_sdiff.mp hk
  exact of_not_not (fun bad => no (mem_filter.mpr ⟨ks,bad⟩))

theorem two_bad {g : Space} {z : ι → Space} (size : g.1 = p)
    (non : parity g ≠ 0) (hp : 2 ≤ p) (many : s.card = 2*p+1)
    (atom : Atom (fun i => project g (z i)) s) :
    ∃ T ⊆ s, T.card ≤ 2 ∧ ∀ i ∈ s \ T, IsCoprime (-(z i).1) (p:ℤ) := by
  have a := line (show 0 < g.1 by omega)
  obtain ⟨φ,kill,_,cover⟩ := a.collapse non
  have dbl := a.double_zero
  rw [size,Int.toNat_natCast] at dbl
  obtain ⟨l,eval⟩ := cyclic_lift dbl
  have h : Colors (fun i => project g (z i)) (fun i => φ (z i)) s p l := by
    refine ⟨atom,many,by omega,?_,?_⟩
    · have zero := atom.zero
      rw [← map_sum] at zero
      obtain ⟨k,e⟩ := (a.kernel _).mp zero
      rw [← map_sum,e,map_zsmul,kill,smul_zero]
    intro u _ zero
    rw [← map_sum] at zero
    obtain ⟨k,e⟩ := cover _ zero
    exact ⟨k,by rw [eval,← map_sum,e]⟩
  have value (i : ι) (_ : i ∈ s) :
      l ((z i).1 : ZMod p) = project g (z i)+project g (z i) := by
    rw [eval,← map_zsmul,relation,two_smul,map_add]
  obtain ⟨T,sub,few,ok⟩ := h.two_bad hp (fun i => (z i).1) value
  exact ⟨T,sub,few,fun i hi => (ok i hi).neg_left⟩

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

open QuotaPair.SmallStep

variable {ι : Type} {A B T : Finset ι} {p : ℕ} {r b P : ℤ} {f : ι → Space}

def LastUnit (p : ℕ) (r b : ℤ) : Prop :=
  ∀ x : ℤ, 0 < x → x ≤ r → IsCoprime x (p:ℤ) → x ≤ b

def ceiling (p : ℕ) (r b : ℤ) : ℤ := (2*(p:ℤ)-1)*b+2*r

def peak (p : ℕ) (r b : ℤ) : ℤ := ceiling p r b / p * p

theorem sum_bound (w : ι → ℤ) (sub : T ⊆ B) (few : T.card ≤ 2)
    (num : B.card = 2*p+1) (br : b ≤ r) (all : ∀ i ∈ B, w i ≤ r)
    (most : ∀ i ∈ B \ T, w i ≤ b) : (∑ i ∈ B, w i) ≤ ceiling p r b := by
  have eq := sum_sdiff (f := w) sub
  have u := sum_le_sum (s := B \ T) most
  have v := sum_le_sum (s := T) (fun i hi => all i (sub hi))
  rw [sum_const,nsmul_eq_mul] at u v
  have n : ((B \ T).card:ℤ) = 2*p+1-(T.card:ℤ) := by
    have := card_sdiff_add_card_eq_card sub
    omega
  rw [n] at u
  have gain := mul_nonneg (show 0 ≤ (2:ℤ)-T.card by omega) (sub_nonneg.mpr br)
  unfold ceiling
  linarith only [eq,u,v,gain]

theorem Data.upper (e : Data f (step Klein) A B p r P) (hp : 2 ≤ p)
    (br : b ≤ r) (last : LastUnit p r b)
    (big : twoThreshold p < P) (top : 2*(p:ℤ)*r+p-1 < P) :
    B.card = 2*p+1 ∧ P = (A.card:ℤ)*p ∧ P ≤ peak p r b := by
  obtain ⟨g,size,non,same,num,atom⟩ := e.two big top
  obtain ⟨T,sub,few,cop⟩ := two_bad size non hp num atom
  have mass : P = (A.card:ℤ)*p := by
    rw [← e.positive,sum_eq_card_nsmul (b := (p:ℤ)) (fun i hi => by
      rw [same i hi,first,size]),nsmul_eq_mul]
  have bound (i : ι) (hi : i ∈ B) : 0 < -(f i).1 ∧ -(f i).1 ≤ r := by
    have val : -r ≤ (f i).1 ∧ (f i).1 < 0 := e.neg i hi
    omega
  have le := sum_bound (fun i => -(f i).1) sub few num br (fun i hi => (bound i hi).2)
    (fun i hi => last _ (bound _ (mem_sdiff.mp hi).1).1 (bound _ (mem_sdiff.mp hi).1).2 (cop i hi))
  rw [sum_neg_distrib] at le
  change -(∑ i ∈ B, step Klein (f i)) ≤ _ at le
  rw [← e.mass,mass] at le
  refine ⟨num,mass,?_⟩
  rw [mass,peak]
  exact mul_le_mul_of_nonneg_right ((Int.le_ediv_iff_mul_le e.hp).mpr le) e.hp.le

theorem Data.all_le (e : Data f (step Klein) A B p r P) (hp : 2 ≤ p)
    (br : b ≤ r) (last : LastUnit p r b)
    (big : twoThreshold p < peak p r b) (top : 2*(p:ℤ)*r+p-1 < peak p r b) :
    P ≤ peak p r b := by
  by_contra! bad
  exact bad.not_ge (e.upper hp br last (big.trans bad) (top.trans bad)).2.2

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaPair.SmallStep

namespace QuotaMoves.Fiber

noncomputable section

variable {ι H : Type} [AddCommGroup H] {s : Finset ι} {d p : ℕ}

theorem level_cap {g : ℤ × H} {z : ι → ℤ × H} (pos : 0 < g.1) (cap : Cap H d)
    (same : ∀ i ∈ s, (z i).1 = g.1) (atom : Atom (fun i => project g (z i)) s) :
    s.card ≤ d := by
  let f := fun i => (z i).2-g.2
  have test (t : Finset ι) (sub : t ⊆ s) :
      (∑ i ∈ t, project g (z i)) = 0 ↔ (∑ i ∈ t, f i) = 0 := by
    have eq (i : ι) (hi : i ∈ t) : project g (z i) = project g (0,f i) := by
      have diff : z i - g = (0,f i) := Prod.ext (sub_eq_zero.mpr (same i (sub hi))) rfl
      rw [← diff,map_sub,(line pos).vanish,sub_zero]
    rw [sum_congr rfl eq,← map_sum,(line pos).kernel,sum_pairs,sum_const_zero]
    constructor
    · rintro ⟨j,h⟩
      have fst := congrArg (step H) h
      rw [map_zsmul,zsmul_eq_mul,Int.cast_id,first,first] at fst
      have j0 := (mul_eq_zero.mp fst.symm).resolve_right pos.ne'
      rw [j0,zero_smul] at h
      exact congrArg Prod.snd h
    intro h
    exact ⟨0,by rw [zero_smul,h]; rfl⟩
  exact cap ι s f ⟨atom.nonempty,(test s Subset.rfl).mp atom.zero,
    fun u us ne z => atom.least u us ne ((test u us).mpr z)⟩

theorem not_unit (hp : 2 ≤ p) : ¬IsCoprime (-(p:ℤ)) (p:ℤ) := by
  rintro ⟨a,b,h⟩
  have dvd : (p:ℤ) ∣ 1 := ⟨b-a,by rw [← h]; ring⟩
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) dvd
  omega

theorem klein_strict {g : Space} {z : ι → Space} (size : g.1 = p) (hp : 2 ≤ p)
    (up : ∀ i ∈ s, (z i).1 ≤ p) (atom : Atom (fun i => project g (z i)) s) :
    (∑ i ∈ s, (z i).1) < 2*(p:ℤ)*p := by
  have pos : 0 < g.1 := by omega
  have pn : 0 < (p:ℤ) := by omega
  have many := (line pos).klein (surject g) ι s _ atom
  by_cases top : s.card = 2*p+1
  · have non : parity g ≠ 0 := by
      intro zero
      have := (line pos).shorter (surject g) zero ι s _ atom
      omega
    obtain ⟨t,sub,few,ok⟩ := two_bad size non hp top atom
    have small (i : ι) (hi : i ∈ s \ t) : (z i).1 ≤ (p:ℤ)-1 := by
      have le := up i (mem_sdiff.mp hi).1
      have ne : (z i).1 ≠ p := fun e => not_unit hp (by simpa only [e] using ok i hi)
      omega
    have le := sum_bound (fun i => (z i).1) sub few top (by omega : (p:ℤ)-1 ≤ p) up small
    unfold ceiling at le
    have h : (2*(p:ℤ)-1)*(p-1 : ℤ)+2*p = 2*p*p-p+1 := by ring
    rw [h] at le
    omega
  have eq : (∑ _i ∈ s, (p:ℤ)) = (s.card:ℤ)*p := by rw [sum_const,nsmul_eq_mul]
  by_cases all' : ∀ i ∈ s, (z i).1 = g.1
  · have := level_cap pos cap_two all' atom
    exact (sum_le_sum up).trans_lt (by rw [eq]; exact (mul_lt_mul_iff_left₀ pn).mpr (by omega))
  push Not at all'
  obtain ⟨i,hi,ne⟩ := all'
  have lt := sum_lt_sum up ⟨i,hi,lt_of_le_of_ne (up i hi) (by omega)⟩
  rw [eq] at lt
  exact lt.trans_le (mul_le_mul_of_nonneg_right (by omega) pn.le)

theorem klein_bound {g : Space} (size : g.1 = p) (hp : 2 ≤ p) :
    PositiveLimit (step Klein) (project g) p ((2*(p:ℤ)-1)*p) := by
  intro α t z legal a
  have pos : 0 < g.1 := by omega
  have less := klein_strict size hp (fun i hi => (legal i hi).2) a
  have zero := a.zero
  rw [← map_sum] at zero
  obtain ⟨j,e⟩ := ((line pos).kernel _).mp zero
  change (∑ i ∈ t, step Klein (z i)) < _ at less
  rw [← map_sum,e,map_zsmul,zsmul_eq_mul,Int.cast_id,first,size] at less
  rw [e,map_zsmul,zsmul_eq_mul,Int.cast_id,first,size]
  have pn : 0 < (p:ℤ) := by omega
  have := (mul_lt_mul_iff_left₀ pn).mp less
  exact mul_le_mul_of_nonneg_right (by omega) pn.le

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber QuotaMoves.PacketSum QuotaPair.SmallStep

namespace QuotaMoves.Transfer

noncomputable section

variable {ι : Type} {s : Finset ι} {v : ι → Space} {g : Space}
variable {p x : ℕ} {c : ℤ}

theorem klein_brief : Brief Klein 2 4 := fun _ _ f h => pair_or_single f h

theorem Blocked.klein_length (bad : Blocked v s g c) (ok : Allowed v s (step Klein) p)
    (size : g.1 = x) (hx : 0 < x) (many : 2*(p:ℤ) ≤ c+1) :
    s.card ≤ 2*x+1 := by
  have pos : 0 < g.1 := by omega
  have ax := line pos
  have ex : g.1.toNat = x := by omega
  have long {t : Finset ι} := bad.long (t := t) ok ax (by omega) (k := 2*x) (by
    rw [first,size,Nat.cast_mul,Nat.cast_ofNat,mul_right_comm]
    exact mul_le_mul_of_nonneg_right many (by omega))
  by_contra! large
  by_cases deg : parity g = 0
  · have cap := ax.shorter (surject g) deg
    obtain ⟨t,ts,a⟩ := has_zero cap (s := s) (by omega) (fun i => project g (v i))
    have bound := cap _ _ _ a
    exact (long ts a.nonempty (by rw [map_sum]; exact a.zero)).not_ge (by omega)
  have nx : NeZero x := ⟨hx.ne'⟩
  obtain ⟨φ,_,_,cover⟩ := ax.collapse deg
  have zero := ax.double_zero
  rw [ex] at zero
  obtain ⟨lift,eval⟩ := cyclic_lift zero
  have factor (z : Space) (hz : φ z = 0) : ∃ k, lift k = project g z := by
    obtain ⟨k,e⟩ := cover _ hz
    exact ⟨(k : ZMod x),by rw [eval,e]⟩
  have big : 4+(x-1)*2 ≤ credit 2 (fun i => φ (v i)) s :=
    le_trans (by omega : 4+(x-1)*2 ≤ s.card) (credit_ge (by decide) _ _)
  obtain ⟨t,ts,live,z,le⟩ := descend (project g) φ lift factor klein_brief (by decide)
    (brief (cyclic_cap x)) big
  exact (long ts live z).not_ge (by omega)

theorem Blocked.klein_max (bad : Blocked v s g c) (ok : Allowed v s (step Klein) p)
    (size : g.1 = x) (hx : 0 < x) (many : 2*(p:ℤ) ≤ c+1) (eq : s.card = 2*x+1) :
    Atom (fun i => project g (v i)) s := by
  have pos : 0 < g.1 := by omega
  have cap := (line pos).klein (surject g)
  obtain ⟨t,ts,a⟩ := has_zero cap (s := s) (by omega) (fun i => project g (v i))
  have large : 2*x < t.card := bad.long ok (line pos) (by omega) (by
    rw [first,size,Nat.cast_mul,Nat.cast_ofNat,mul_right_comm]
    exact mul_le_mul_of_nonneg_right many (by omega)) ts a.nonempty (by rw [map_sum]; exact a.zero)
  have same := eq_of_subset_of_card_le ts (by omega)
  rwa [← same]

theorem Blocked.klein_top (bad : Blocked v s g c) (ok : Allowed v s (step Klein) p)
    (size : g.1 = p) (hp : 2 ≤ p) (many : 2*(p:ℤ) ≤ c+1) :
    step Klein (∑ i ∈ s, v i) ≤ 2*(p:ℤ)*(p-1)+1 := by
  have pos : 0 < g.1 := by omega
  have free := bad.free ok (line pos) (klein_bound size hp) (by
    rw [first,size]; exact mul_le_mul_of_nonneg_right (by omega) (by omega))
  have n := short ((line pos).klein (surject g)) free
  have w := free_work_lt free size (by omega) cap_two (by decide)
  have cost := joint_cost hp ok
  have nonneg := mul_nonneg (by omega : 0 ≤ (p:ℤ)) (by omega : 0 ≤ (p:ℤ)-2)
  have le := mul_le_mul_of_nonneg_right (by omega : (s.card:ℤ) ≤ 2*(p:ℤ)) nonneg
  have h : (work p v s:ℤ) ≤ 3*(p:ℤ)-1 := by omega
  apply (mul_le_mul_iff_right₀ (by omega : 0 < (p:ℤ)-1)).mp
  linarith only [cost,le,h]

theorem Blocked.klein_bottom (bad : Blocked v s g c) (ok : Allowed v s (step Klein) p)
    (size : g.1 = x) (hx : 0 < x) (many : 2*(p:ℤ) ≤ c+1) (low : x+2 ≤ p) :
    step Klein (∑ i ∈ s, v i) < ((p:ℤ)-1)*(2*p-1)+1+g.1 := by
  have len := bad.klein_length ok size hx many
  have le := ok.weigh.trans (mul_le_mul_of_nonneg_right
    (by omega : (s.card:ℤ) ≤ 2*(x:ℤ)+1) (by omega))
  have h := mul_le_mul_of_nonneg_right (by omega : (x:ℤ) ≤ (p:ℤ)-2)
    (by omega : 0 ≤ 2*(p:ℤ)-1)
  linarith

theorem Blocked.klein_next (bad : Blocked v s g c) (ok : Allowed v s (step Klein) p)
    (size : g.1 = x) (hx : 0 < x) (many : 2*(p:ℤ) ≤ c+1) (near : x+1 = p) :
    step Klein (∑ i ∈ s, v i) ≤ 2*(p:ℤ)*x ∨
      ((c+1)*g.1 < step Klein (∑ i ∈ s, v i) ∧
       step Klein (∑ i ∈ s, v i) ≤ (2*(p:ℤ)+1)*x + (if x = 1 then 1 else 0)) := by
  have len := bad.klein_length ok size hx many
  by_cases eq : s.card = 2*x+1
  · have pos : 0 < g.1 := by omega
    have a := bad.klein_max ok size hx many eq
    have z : project g (∑ i ∈ s, v i) = 0 := by rw [map_sum]; exact a.zero
    refine Or.inr ⟨bad.gap ok (line pos) Subset.rfl a.nonempty z,?_⟩
    obtain ⟨j,e⟩ := ((line pos).kernel _).mp z
    have le := ok.weigh
    rw [eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at le
    have bound : step Klein (∑ i ∈ s, v i) ≤ (2*(p:ℤ)+1)*x+1 := by
      have eq' : (p:ℤ) = x+1 := by omega
      rw [eq'] at le ⊢
      linarith
    split
    · exact bound
    rw [e,map_zsmul,zsmul_eq_mul,Int.cast_id,first,size] at bound ⊢
    have top : j ≤ 2*(p:ℤ)+1 := by
      by_contra! bigger
      have hi := mul_le_mul_of_nonneg_right
        (by omega : 2*(p:ℤ)+2 ≤ j) (show 0 ≤ (x:ℤ) by omega)
      linarith only [hi,bound,show 2 ≤ (x:ℤ) by omega]
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right top (by omega)
  left
  have le := ok.weigh.trans (mul_le_mul_of_nonneg_right
    (by omega : (s.card:ℤ) ≤ 2*(x:ℤ)) (by omega))
  rwa [mul_right_comm] at le

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaPair.SmallStep

namespace QuotaMoves.Transfer

noncomputable section

variable {p : ℕ} {c L : ℤ}

def height (p x : ℤ) := 2*p*x + (if x = 1 then p else x)

def threshold (p x c : ℤ) :=
  if (c+1)*x < height p x then height p x - x + 1 else 2*p*x - x + 1

def kleinLevel (p c : ℤ) := threshold p (max 1 (p-1)) c

theorem threshold_iff {p x : ℤ} (hp : 0 < p) (hx : 0 < x) :
    threshold p x c ≤ L ↔ 2*p*x < L+x ∧ ((c+1)*x < height p x → height p x < L+x) := by
  have e : 2*p*x ≤ height p x := by unfold height; split <;> omega
  unfold threshold
  split <;> constructor <;> intro h <;> omega

theorem klein_up_one (many : 2 ≤ c+1) (large : kleinLevel 1 c ≤ L) : Every Klein 1 c L := by
  change threshold 1 1 c ≤ L at large
  have levels := (threshold_iff (by decide : (0:ℤ) < 1) (by decide : (0:ℤ) < 1)).mp large
  have hg : height 1 1 = 3 := by decide
  by_cases short : c+1 < 3
  · apply upper_one (by decide) klein_brief (by omega)
    have e := levels.2 (by omega)
    omega
  apply upper_one (by decide) (brief cap_two) (by omega)
  omega

theorem klein_up (hp : 0 < p) (many : 2*(p:ℤ) ≤ c+1) (large : kleinLevel p c ≤ L) :
    Every Klein p c L := by
  by_cases one : p = 1
  · subst p
    norm_num at many large
    exact klein_up_one many large
  let x := p-1
  have hx : 0 < x := by omega
  have eq : (x:ℤ) = (p:ℤ)-1 := by omega
  rw [kleinLevel,max_eq_right (by omega),← eq,threshold_iff (by omega) (by omega)] at large
  have low : ((p:ℤ)-1)*(2*p-1)+1 ≤ L := by
    have e := large.1
    rw [eq] at e
    linarith
  intro g pos hi
  apply Limit.stable
  intro α s v ok bad
  rw [show step Klein g = g.1 from rfl]
  by_cases full : g.1 = p
  · have h := bad.klein_top ok full (by omega) many
    linarith
  by_cases next : g.1 = x
  · rw [next]
    rcases bad.klein_next ok next hx many (by omega) with le|⟨lt,le⟩
    · exact le.trans_lt large.1
    have cost : step Klein (∑ i ∈ s, v i) ≤ height p x := by
      unfold height
      by_cases small : x = 1
      · rw [ite_eq_left (by omega : (x:ℤ) = 1)]
        rw [ite_eq_left small] at le
        linarith
      rw [ite_eq_right (by omega : (x:ℤ) ≠ 1)]
      rw [ite_eq_right small] at le
      linarith
    rw [next] at lt
    exact cost.trans_lt (large.2 (lt.trans_le cost))
  have size : g.1 = g.1.toNat := (Int.toNat_of_nonneg pos.le).symm
  have h := bad.klein_bottom ok size (by omega) many (by omega)
  exact h.trans_le (by omega)

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q] {s : Finset ι}

theorem atom_of_delete {f : ι → G} {a : ι} (ha : a ∈ s) (z : ∑ i ∈ s, f i = 0)
    (free : ∀ t ⊆ s, a ∉ t → t.Nonempty → (∑ i ∈ t, f i) ≠ 0) : Atom f s := by
  refine ⟨⟨a,ha⟩,z,?_⟩
  intro t sub live zero
  by_contra bad
  have inside : a ∈ t := by
    by_contra no
    exact free t sub no live zero
  exact free (s \ t) sdiff_subset (fun h => (mem_sdiff.mp h).2 inside)
    (sdiff_nonempty.mpr (fun back => bad (Subset.antisymm sub back))) (remove_zero sub z zero)

theorem split_model [DecidableEq ι] {n : ℕ} {a b : ι} {u v z : Q} {f : ι → Q}
    (na : a ∉ s) (nb : b ∉ insert a s) (size : s.card = n)
    (old : ∀ i ∈ s, f i = u) (left : f a = v) (right : f b = z)
    (pair : v+z = u) (period : (n+1) • u = 0)
    (few : ∀ k : ℕ, 0 < k → k ≤ n → k • u ≠ 0)
    (extra : ∀ k : ℕ, k ≤ n → v + k • u ≠ 0) :
    Atom f (insert b (insert a s)) := by
  apply atom_of_delete (mem_insert_self ..)
  · rw [sum_insert nb,sum_insert na,sum_eq_card_nsmul old,size,left,right,
      ← add_assoc,add_comm z,pair,add_comm,← succ_nsmul,period]
  intro t sub no live
  have below : t ⊆ insert a s := fun i hi =>
    (mem_insert.mp (sub hi)).resolve_left (by rintro rfl; exact no hi)
  by_cases has : a ∈ t
  · have support : t.erase a ⊆ s := fun i hi =>
      (mem_insert.mp (below (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have le := (card_le_card support).trans_eq size
    rw [← add_sum_erase t f has,left,sum_eq_card_nsmul (fun i hi => old _ (support hi))]
    exact extra _ le
  have support : t ⊆ s := fun i hi =>
    (mem_insert.mp (below hi)).resolve_left (by rintro rfl; exact has hi)
  rw [sum_eq_card_nsmul (fun i hi => old _ (support hi))]
  exact few _ (card_pos.mpr live) ((card_le_card support).trans_eq size)

theorem PositiveLimit.construction {w : G →+ ℤ} {π : G →+ Q} {p M : ℤ}
    (bound : PositiveLimit w π p M) (n : ℕ) (u v z : G)
    (okU : 0 < w u ∧ w u ≤ p) (okV : 0 < w v ∧ w v ≤ p) (okZ : 0 < w z ∧ w z ≤ p)
    (pair : π v + π z = π u) (period : (n+1) • π u = 0)
    (few : ∀ k : ℕ, 0 < k → k ≤ n → k • π u ≠ 0)
    (extra : ∀ k : ℕ, k ≤ n → π v + k • π u ≠ 0) :
    w z + (w v + (n:ℤ)*w u) ≤ M := by
  let f := fun i : ℕ => if i < n then u else if i = n then v else z
  have a : n ∉ range n := by simp
  have b : n+1 ∉ insert n (range n) := by simp
  have base (i : ℕ) (hi : i ∈ range n) : f i = u := by simp [f,mem_range.mp hi]
  have atV : f n = v := by simp [f]
  have atZ : f (n+1) = z := by simp [f]
  have good (i : ℕ) (hi : i ∈ insert (n+1) (insert n (range n))) : 0 < w (f i) ∧ w (f i) ≤ p := by
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|h
    · rwa [atZ]
    · rwa [atV]
    rwa [base i h]
  have data := bound ℕ _ f good (split_model a b (card_range n)
    (fun i hi => congrArg π (base i hi)) (congrArg π atV) (congrArg π atZ) pair period few extra)
  rw [sum_insert b,sum_insert a,sum_eq_card_nsmul base,card_range,atV,atZ,map_add,map_add,
    map_nsmul,nsmul_eq_mul] at data
  exact data

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Fiber QuotaMoves.Tail QuotaMoves.PacketSum

namespace QuotaMoves.Transfer

noncomputable section

variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {w : G →+ ℤ} {π : G →+ Q} {g : G} {p c L : ℤ}

theorem Limit.model (bound : Limit w p g c L) (ax : Axis w g π) (n : ℕ) (u v z : G)
    (okU : 0 < w u ∧ w u ≤ p) (okV : 0 < w v ∧ w v ≤ p) (okZ : 0 < w z ∧ w z ≤ p)
    (pair : π v + π z = π u) (period : (n+1) • π u = 0)
    (few : ∀ k : ℕ, 0 < k → k ≤ n → k • π u ≠ 0)
    (extra : ∀ k : ℕ, k ≤ n → π v + k • π u ≠ 0) :
    w v + (n:ℤ)*w u < L+w g ∧
      ((c+1)*w g < w z + (w v + (n:ℤ)*w u) → w z + (w v + (n:ℤ)*w u) < L+w g) := by
  let f := fun i : ℕ => if i < n then u else if i = n then v else z
  have a : n ∉ range n := by simp
  have b : n+1 ∉ insert n (range n) := by simp
  have base (i : ℕ) (hi : i ∈ range n) : f i = u := by simp [f,mem_range.mp hi]
  have atV : f n = v := by simp [f]
  have atZ : f (n+1) = z := by simp [f]
  have good (i : ℕ) (hi : i ∈ insert (n+1) (insert n (range n))) : 0 < w (f i) ∧ w (f i) ≤ p := by
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|h
    · rwa [atZ]
    · rwa [atV]
    rwa [base i h]
  have atom := split_model (f := fun i => π (f i)) a b (card_range n)
    (fun i hi => congrArg π (base i hi)) (congrArg π atV) (congrArg π atZ) pair period few extra
  have smaller : Avoids (fun i => π (f i)) (insert n (range n)) := by
    intro t sub live zero
    have full := atom.least t (sub.trans (subset_insert ..)) live zero
    exact b (sub (full.symm ▸ mem_insert_self ..))
  have left : w (∑ i ∈ insert n (range n), f i) = w v + (n:ℤ)*w u := by
    rw [sum_insert a,sum_eq_card_nsmul base,card_range,atV,map_add,map_nsmul,nsmul_eq_mul]
  have right : w (∑ i ∈ insert (n+1) (insert n (range n)), f i) = w z + (w v + (n:ℤ)*w u) := by
    rw [sum_insert b,atZ,map_add,left]
  constructor
  · rw [← left]
    exact bound _ _ f (fun i hi => good i (mem_insert_of_mem hi)) (free_blocked smaller ax)
  rw [← right]
  exact fun big => bound _ _ f good (atom_blocked atom ax big)

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.PacketSum QuotaPair

namespace QuotaMoves.Transfer

noncomputable section

variable {H : Type} [AddCommGroup H] {p d : ℕ} {c L : ℤ} {b : H}

theorem Every.many (h : Every H p c L) (hc : 0 ≤ c) (hp : 0 < p)
    (per : ExactPeriod d b) : (d:ℤ)*p ≤ c+1 := by
  by_contra! small
  have pos : 0 < (p:ℤ) := by omega
  let g : ℤ × H := (1,0)
  let v : ℤ × H := (p,b)
  let n := (L+1).toNat
  have lim := (every_iff hc).mp h g (by exact Int.one_pos) (by exact pos)
  have block : Blocked (fun _ : ℕ => v) (range n) g c := by
    intro t _ j lo hi eq
    rw [sum_const,← natCast_zsmul] at eq
    have first := congrArg (step H) eq
    rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id] at first
    change (t.card:ℤ)*p = j*1 at first
    rw [mul_one] at first
    have tag : (t.card:ℤ) • b = j • (0:H) := congrArg Prod.snd eq
    rw [smul_zero] at tag
    exact per.2 _ ((mul_pos_iff_of_pos_right pos).mp (first.symm ▸ lo))
      ((mul_lt_mul_iff_left₀ pos).mp (by rw [first]; omega)) tag
  have out := lim _ _ _ (fun _ _ => ⟨pos,le_rfl⟩) block
  rw [sum_const,card_range,map_nsmul,nsmul_eq_mul] at out
  change (n:ℤ)*p < L+1 at out
  have := le_mul_of_one_le_right (by omega : 0 ≤ (n:ℤ)) pos
  omega

theorem adjacent {x : ℤ} (hx : 0 < x) (per : ExactPeriod d b)
    {k : ℤ} (lo : 0 < k) (hi : k < x*d) :
    k • project (x,b) (x+1,b) ≠ 0 := by
  intro z
  rw [← map_zsmul,(line (g := (x,b)) hx).kernel] at z
  obtain ⟨j,e⟩ := z
  have t := congrArg (step H) e
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,first,first] at t
  change k*(x+1) = j*x at t
  have eq : (j-k)*x = k := by linarith
  have pos := (mul_pos_iff_of_pos_right hx).mp (show 0 < (j-k)*x by rwa [eq])
  have lt := (mul_lt_mul_iff_left₀ hx).mp (show (j-k)*x < (d:ℤ)*x by rw [eq,mul_comm]; exact hi)
  have tag : k • b = j • b := congrArg Prod.snd e
  exact per.2 _ pos lt (by rw [sub_smul,tag,sub_self])

theorem Every.repeat_bound {g v : ℤ × H} (h : Every H p c L) (hc : 0 ≤ c)
    (pos : 0 < g.1) (hi : g.1 ≤ p) (ok : 0 < v.1 ∧ v.1 ≤ p) {m : ℤ} (hm : 0 < m)
    (few : ∀ k : ℤ, 0 < k → k < m → k • project g v ≠ 0) :
    (m-1)*v.1 < L+g.1 := by
  let n := (m-1).toNat
  have size : (n:ℤ) = m-1 := Int.toNat_of_nonneg (by omega)
  have free : Avoids (fun _ : ℕ => project g v) (range n) := by
    intro t sub live
    rw [sum_const,← natCast_zsmul]
    have t1 := card_pos.mpr live
    have t2 := (card_le_card sub).trans_eq (card_range n)
    exact few _ (by omega) (by omega)
  have out := (every_iff hc).mp h g pos hi _ _ (fun _ => v) (fun _ _ => ok)
    (free_blocked free (line pos))
  rw [sum_const,card_range,map_nsmul,nsmul_eq_mul,size] at out
  exact out

theorem Every.weight (h : Every H p c L) (hc : 0 ≤ c) (hp : 2 ≤ p) (hd : 0 < d)
    (per : ExactPeriod d b) : ((p:ℤ)-1)*(p*(d:ℤ)-2) ≤ L := by
  let x := (p:ℤ)-1
  have hx : 0 < x := by omega
  have t := h.repeat_bound (g := (x,b)) (v := (x+1,b)) hc hx
    (by change x ≤ (p:ℤ); omega) (by change 0 < x+1 ∧ x+1 ≤ p; omega)
    (mul_pos hx (by omega : 0 < (d:ℤ))) (fun _ lo hi => adjacent hx per lo hi)
  change (x*d-1)*(x+1) < L+x at t
  dsimp [x] at t
  linarith

theorem Every.weight_one (h : Every H 1 c L) (hc : 0 ≤ c) (hd : 0 < d)
    (per : ExactPeriod d b) : (d:ℤ)-1 ≤ L := by
  have few (k : ℤ) (lo : 0 < k) (hi : k < d) :
      k • project (1,(0:H)) (1,b) ≠ 0 := by
    intro z
    rw [← map_zsmul,(line (g := (1,(0:H))) Int.one_pos).kernel] at z
    obtain ⟨j,e⟩ := z
    have tag : k • b = j • (0:H) := congrArg Prod.snd e
    exact per.2 _ lo hi (by rwa [smul_zero] at tag)
  have t := h.repeat_bound (g := (1,0)) (v := (1,b)) hc Int.one_pos
    (by simp) (by simp) (by omega : 0 < (d:ℤ)) few
  change ((d:ℤ)-1)*1 < L+1 at t
  omega

theorem cyclic_period (d : ℕ) : ExactPeriod d (1 : ZMod d) := by
  constructor
  · rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  intro k lo hi z
  rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  exact hi.not_ge (Int.le_of_dvd lo z)

theorem cyclic_iff (hp : 2 ≤ p) (hd : 0 < d) (hc : 0 ≤ c) :
    Every (ZMod d) p c L ↔ (d:ℤ)*p ≤ c+1 ∧ ((p:ℤ)-1)*(p*(d:ℤ)-2) ≤ L := by
  have nz : NeZero d := ⟨hd.ne'⟩
  exact ⟨fun h => ⟨h.many hc (by omega) (cyclic_period d),h.weight hc hp hd (cyclic_period d)⟩,
    fun h => upper hp hd (brief (cyclic_cap d)) h.1 h.2⟩

theorem cyclic_one_iff (hd : 0 < d) (hc : 0 ≤ c) :
    Every (ZMod d) 1 c L ↔ (d:ℤ) ≤ c+1 ∧ (d:ℤ)-1 ≤ L := by
  have nz : NeZero d := ⟨hd.ne'⟩
  exact ⟨fun h => ⟨by simpa using h.many hc (by decide) (cyclic_period d),
    h.weight_one hc hd (cyclic_period d)⟩,fun h => upper_one hd (brief (cyclic_cap d)) h.1 h.2⟩

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

variable {q : ι → Klein}

structure Joint (f : ι → ℤ) (q : ι → Klein) (s : Finset ι) : Prop extends Data f s where
  joint : Atom (fun i => (f i,q i)) s

theorem has_two (a : Atom f t) (g : Data f t) (none : count t f 1 = 0) : 1 ≤ count t f 2 := by
  have pos := card_pos.mpr (a.both g.nz).1
  have := g.sizes.1
  omega

theorem monos (sub : t ⊆ s) (f : ι → ℤ) (v : ℤ) : count t f v ≤ count s f v := by
  unfold count
  exact_mod_cast card_le_card (filter_subset_filter _ sub)

namespace Joint

variable (h : Joint f q s)
include h

theorem limit : score s f ≤ 6 ∧ (down s f).card ≤ 6 :=
  h.toData.cap (d := 3) h.joint (fun _ _ a => (klein_ceiling _).bound (by decide) a)

theorem three (big : 5 ≤ (down s f).card) (b : Packets f s B) : B.card = 3 := by
  have := (klein_ceiling _).bound (by decide) (b.labels h.joint)
  have := h.toData.few b
  omega

theorem uniform {v : ℤ} (big : 5 ≤ (down s f).card) (many : 3 < count s f v)
    (b : Packets f s B) (each : ∀ t ∈ B, 1 ≤ count t f v) :
    ∃ A : Klein, ∀ i ∈ s, f i = v → q i = A := by
  have three := h.three big b
  have large : ∃ t ∈ B, 1 < count t f v := by
    by_contra! tiny
    have le := sum_le_sum tiny
    rw [(packet_sizes b v).2.2,sum_const,nsmul_eq_mul,three] at le
    omega
  obtain ⟨t,ht,lt⟩ := large
  unfold count at lt
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp
    (show 1 < (t.filter (fun i => f i = v)).card by omega)
  obtain ⟨it,iv⟩ := mem_filter.mp hi
  obtain ⟨jt,jv⟩ := mem_filter.mp hj
  refine ⟨q i,?_⟩
  intro k hk fk
  funext z
  refine b.uniform h.joint (klein_ceiling _) (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod 2) z)
    three.ge ht it jt ne (iv.trans jv.symm) ?_ hk (fk.trans iv.symm)
  intro u hu
  have one := each u hu
  unfold count at one
  obtain ⟨l,hv⟩ := card_pos.mp (show 0 < (u.filter (fun i => f i = v)).card by omega)
  exact ⟨l,(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans iv.symm⟩

theorem odd_uniform (big : 5 ≤ (down s f).card) (many : 3 < count s f 2)
    (odd : ∀ i ∈ down s f, (-f i) % 2 = 1) (few : count s f 1 ≤ 1) :
    ∃ A : Klein, ∀ i ∈ s, f i = 2 → q i = A := by
  by_cases one : count s f 1 = 0
  · obtain ⟨B,b⟩ := packets h.zero
    refine h.uniform big many b (fun t ht => has_two (b.small _ ht)
      (h.toData.sub (b.sub ht) (b.small _ ht).zero) ?_)
    have := monos (b.sub ht) f 1
    have := count_nonneg t f 1
    omega
  have x := count_nonneg s f 1
  have mass := h.toData.sizes.2
  have step : ∃ j ∈ down s f, 3 ≤ -f j := by
    by_contra! small
    have unit (i : ι) (hi : i ∈ down s f) : -f i = 1 := by
      have := small _ hi
      have := odd _ hi
      have := (mem_filter.mp hi).2
      omega
    have := h.toData.negative
    rw [sum_eq_card_nsmul unit,nsmul_eq_mul,mul_one] at this
    have := h.limit.2
    omega
  obtain ⟨j,hj,large⟩ := step
  have rest : -f j ≤ weight s f := by
    rw [← h.toData.negative]
    exact single_le_sum (f := fun i => -f i) (fun _ hi => neg_nonneg.mpr (mem_filter.mp hi).2.le) hj
  have := odd _ hj
  obtain ⟨t,sub,a,_,l,k⟩ := h.toData.take_single (l := 1) (k := (-f j)/2)
    hj (by omega) (by omega) (by omega)
  obtain ⟨B,b,ht⟩ := packets_with h.zero sub a
  apply h.uniform big many b
  intro u hu
  by_cases ut : u = t
  · rw [ut,k]; omega
  have uw : u ⊆ s \ t := fun _ hi =>
    mem_sdiff.mpr ⟨b.sub hu hi,fun m => disjoint_left.mp (b.separate hu ht ut) hi m⟩
  have := (subset_counts sub f 1).2.2
  have := monos uw f 1
  have := count_nonneg u f 1
  exact has_two (b.small _ hu) (h.toData.sub (b.sub hu) (b.small _ hu).zero) (by omega)

end Joint

end SmallStep

end

end QuotaPair
end
