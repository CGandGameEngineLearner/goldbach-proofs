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
import Conjectures.Goldbach.PrimitivePairGrowthLaws.PartD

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
open QuotaMoves.Tail QuotaMoves.PacketSum

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q H : Type} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ} {g : G}
variable {s U : Finset ι} {u p q h : ℤ} {d n : ℕ} {D : ℕ → ℕ}

def loss (q : ℤ) (d : ℕ) : ℤ := 2*q-2+((d-1:ℕ):ℤ)

theorem reserve [Fintype Q] (a : Axis w g π) (cap : Cap Q d)
    (order : (Fintype.card Q:ℤ) ≤ q) (sub : U ⊆ s) (hp : 0 < p)
    (pos : ∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p) (band : Band w f U u)
    (hu : 0 < u) (freq : Popular f U g)
    (large : p*d+u*loss q d < ∑ i ∈ U, w (f i)) : Reserve f s w π g := by
  intro r rs free
  have shortR := short cap free
  have out (i : ι) (hi : i ∈ r) : π (f i) ≠ 0 :=
    fun z => free {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (by rw [sum_singleton,z])
  obtain ⟨t,c,e⟩ := longest f (s \ r) a
  have st := e.sub.trans sdiff_subset
  have few := e.band_rest a sub (fun i hi => (pos i hi).1) band freq out
  have incl : U \ t ⊆ (U \ r) \ t ∪ r := by
    intro i hi
    by_cases hit : i ∈ r
    · exact mem_union_right _ hit
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hit⟩,(mem_sdiff.mp hi).2⟩)
  have size := (card_le_card incl).trans (card_union_le _ _)
  have low : ((U \ t).card:ℤ) ≤ loss q d := by unfold loss; omega
  have le := sum_le_sum (s := U \ t) (fun i hi => (band i (mem_sdiff.mp hi).1).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at le
  have small := le.trans (mul_le_mul_of_nonneg_left low hu.le)
  have total := sum_sdiff (f := fun i => w (f i)) (show U ∩ t ⊆ U from inter_subset_left)
  have eq : U \ (U ∩ t) = U \ t := by ext; simp only [mem_sdiff,mem_inter]; tauto
  rw [eq] at total
  have part := sum_le_sum_of_subset_of_nonneg (show U ∩ t ⊆ t from inter_subset_right)
    (f := fun i => w (f i)) (fun i hi _ => (pos i (st hi)).1.le)
  rw [e.toSpan.weight w] at part
  have wide : (d:ℤ)*p ≤ c*w g := by rw [mul_comm]; omega
  have left := e.free a cap hp (fun i hi => pos i (mem_sdiff.mp hi).1)
    (by rw [add_mul,one_mul]; have := a.pos; omega)
  refine ⟨t,e.sub,c,e.toSpan,?_⟩
  have rem := cost_le cap hp.le (fun i hi => (pos i (mem_sdiff.mp (mem_sdiff.mp hi).1).1).2) left
  rw [sub_mul,one_mul] at rem
  omega

def cost (p h : ℤ) (D : ℕ → ℕ) (u : ℕ) : ℤ :=
  p*D u + (u:ℤ)*loss (u*h) (D u)

theorem cost_nonneg (hp : 0 ≤ p) (hh : 0 < h) (hu : 0 < n) :
    0 ≤ cost p h D n := by
  have hn : 0 < (n:ℤ) := by omega
  have := mul_pos hn hh
  exact add_nonneg (mul_nonneg hp (Nat.cast_nonneg _))
    (mul_nonneg hn.le (by unfold loss; omega))

theorem interval (book : Catalog w n h D) (hn : 0 < n)
    (pos : ∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ n)
    (large : budget (cost n h D) n < ∑ i ∈ s, w (f i)) :
    ∃ (g : G) (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (π : G →+ Q),
      (∃ i ∈ s, f i = g) ∧ Axis w g π ∧ w g ≤ n ∧ Cap Q (D n) ∧ Full f s w π := by
  obtain ⟨u,hu,up,V,sub,ne,band,richV⟩ := rich (cost n h D)
    (fun _ hz => cost_nonneg (Nat.cast_nonneg _) book.order_pos hz) pos large
  obtain ⟨g,freq⟩ := popular f ne
  obtain ⟨i,iv,eq⟩ := freq.1
  have lo := (pos i (sub iv)).1
  have hi := (band i iv).2
  rw [eq] at lo hi
  obtain ⟨Q,inst,fin,π,a,order,cap⟩ := book.realize u hu up g lo hi
  have hp : 0 < (n:ℤ) := by omega
  have ready := reserve a cap order sub hp pos band (by omega) freq richV
  exact ⟨g,Q,inst,fin,π,⟨i,sub iv,eq⟩,a,by omega,fun α r v m =>
    (cap α r v m).trans (book.bound u hu up),ready.full a (fun i hi => (pos i hi).1.le)⟩

theorem transfer {z : ι → ℤ × H} {u : ℤ × H} {ρ : ℤ × H →+ Q}
    (a : Axis (step H) u ρ) (h : Full z s (step H) ρ) :
    Full z s (step H) (project u) := by
  have down (y : ℤ × H) (l : Below z s (step H) (project u) y) :
      Below z s (step H) ρ y := by
    obtain ⟨t,ts,eq,le⟩ := l
    refine ⟨t,ts,?_,le⟩
    rw [← sub_eq_zero,← map_sub,a.kernel,← (line (show 0 < u.1 from a.pos)).kernel,
      map_sub,eq,sub_self]
  exact fun y lo hi => h y (down _ lo) (down _ hi)

theorem product [Fintype H] {z : ι → ℤ × H} (hn : 0 < n)
    (mono : Monotone D) (lim : Bounds H D)
    (pos : ∀ i ∈ s, 0 < (z i).1 ∧ (z i).1 ≤ n)
    (large : budget (cost n (Fintype.card H) D) n < ∑ i ∈ s, (z i).1) :
    ∃ u : ℤ × H, (∃ i ∈ s, z i = u) ∧ 0 < u.1 ∧ u.1 ≤ n ∧ Full z s (step H) (project u) := by
  obtain ⟨u,Q,inst,_,ρ,mem,a,top,_,ok⟩ := interval (f := z) (s := s) (build n mono lim) hn pos large
  exact ⟨u,mem,a.pos,top,transfer a ok⟩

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
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ}
variable {A B u v : Finset ι} {d : ℕ} {p : ℤ}

structure Balance (f : ι → G) (A B : Finset ι) (w : G →+ ℤ) : Prop where
  dis : Disjoint A B
  live : B.Nonempty
  pos : ∀ i ∈ A, 0 < w (f i)
  neg : ∀ i ∈ B, w (f i) < 0
  zero : ∑ i ∈ A ∪ B, f i = 0

def need (f : ι → G) (u : Finset ι) := -(∑ i ∈ u, f i)

theorem Balance.eq (e : Balance f A B w) : (∑ i ∈ A, f i) = need f B := by
  have h := e.zero
  rw [sum_union e.dis] at h
  exact eq_neg_of_add_eq_zero_left h

theorem Balance.other (e : Balance f A B w) (ub : u ⊆ B) :
    (∑ i ∈ A, f i) - need f u = need f (B \ u) := by
  rw [e.eq,need,need,need,rest ub]
  abel

theorem Balance.pair (e : Balance f A B w) (ub : u ⊆ B) (va : v ⊆ A) :
    (∑ i ∈ v ∪ u, f i) = 0 ↔ (∑ i ∈ v, f i) = need f u := by
  rw [sum_union (disjoint_of_subset_left va (disjoint_of_subset_right ub e.dis)),need]
  exact ⟨eq_neg_of_add_eq_zero_left,fun h => by rw [h,neg_add_cancel]⟩

theorem Balance.atom (e : Balance f A B w) :
    Atom f (A ∪ B) ↔ ∀ u ⊆ B, Hit f A (need f u) → u = ∅ ∨ u = B := by
  constructor
  · rintro a u ub ⟨v,va,eq⟩
    rcases u.eq_empty_or_nonempty with null|live
    · exact Or.inl null
    have full := a.least (v ∪ u) (union_subset_union va ub) (live.mono subset_union_right)
      ((e.pair ub va).mpr eq)
    right
    refine Subset.antisymm ub ?_
    intro i hi
    have hu : i ∈ v ∪ u := full.symm ▸ mem_union_right _ hi
    exact (mem_union.mp hu).resolve_left fun h => disjoint_left.mp e.dis (va h) hi
  intro only
  refine ⟨e.live.mono subset_union_right,e.zero,?_⟩
  intro t ts live z
  have ua : t \ B ⊆ A := fun i hi =>
    (mem_union.mp (ts (mem_sdiff.mp hi).1)).resolve_right (mem_sdiff.mp hi).2
  have vb : t ∩ B ⊆ B := inter_subset_right
  have joined : (t \ B) ∪ (t ∩ B) = t := by
    ext; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have hit := (e.pair vb ua).mp (by rwa [joined])
  have no (r : Finset ι) (sub : r ⊆ A) (zero : ∑ i ∈ r, f i = 0) : r = ∅ := by
    by_contra bad
    have large := sum_pos (s := r) (fun i hi => e.pos i (sub hi)) (nonempty_iff_ne_empty.mpr bad)
    rw [← map_sum,zero,map_zero] at large
    omega
  rcases only _ vb ⟨_,ua,hit⟩ with empty|all'
  · rw [empty,need,sum_empty,neg_zero] at hit
    rw [empty,no _ ua hit,union_empty] at joined
    exact (live.ne_empty joined.symm).elim
  rw [all',← e.eq] at hit
  have small := no _ (show A \ (t \ B) ⊆ A from sdiff_subset) (by rw [rest ua,hit,sub_self])
  have eq : t \ B = A := Subset.antisymm ua (sdiff_eq_empty_iff_subset.mp small)
  rw [eq,all'] at joined
  exact joined.symm

theorem Balance.split (e : Balance f A B w) (h : Full f A w π) (ub : u ⊆ B) :
    Hit f A (need f u) ↔ Below f A w π (need f u) ∧ Below f A w π (need f (B \ u)) := by
  rw [h.iff,e.other ub]

def Test (f : ι → G) (A : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (p : ℤ)
    (d : ℕ) (u : Finset ι) : Prop :=
  ∃ t ⊆ A, t.card < d ∧ π (∑ i ∈ t, f i) = π (need f u) ∧
    w (∑ i ∈ t, f i) ≤ min (w (need f u)) (((d:ℤ)-1)*p)

theorem Balance.short_test (e : Balance f A B w) (h : Full f A w π)
    (cap : Cap Q d) (hp : 0 ≤ p) (up : ∀ i ∈ A, w (f i) ≤ p) :
    Atom f (A ∪ B) ↔ ∀ u ⊆ B, Test f A w π p d u → Test f A w π p d (B \ u) →
      u = ∅ ∨ u = B := by
  have pos := fun i hi => And.intro (e.pos i hi).le (up i hi)
  have rule (u : Finset ι) : Below f A w π (need f u) ↔ Test f A w π p d u :=
    below_short cap hp pos
  rw [e.atom]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro ub
  rw [e.split h ub,rule,rule,and_imp]

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Fiber QuotaMoves.Tail

namespace QuotaMoves.Census

noncomputable section

variable {ι κ G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {h : κ → G} {s t : Finset ι} {a : Finset κ} {w : G →+ ℤ}
variable {π : G →+ Q} {y z u v : G} {p L : ℤ} {d C : ℕ}

def Trim (f : ι → G) (s : Finset ι) (h : κ → G) (a : Finset κ) (C : ℕ) : Prop :=
  ∀ z, min (rowCount s f z) C = min (rowCount a h z) C

def Agree (w : G →+ ℤ) (π : G →+ Q) (L : ℤ) (y z : G) : Prop :=
  π y = π z ∧ min (w y) L = min (w z) L

omit [AddCommGroup G] in
theorem row_insert {i : ι} (out : i ∉ t) (f : ι → G) (z : G) :
    rowCount (insert i t) f z = rowCount t f z + if f i = z then 1 else 0 := by
  unfold rowCount
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun hit => out (mem_filter.mp hit).1)]
  simp

theorem copy (rows : ∀ z, rowCount t f z ≤ rowCount a h z) :
    ∃ b ⊆ a, (∑ i ∈ b, h i) = ∑ i ∈ t, f i := by
  induction t using Finset.induction_on generalizing a with
  | empty => exact ⟨∅,empty_subset _,by simp⟩
  | @insert i t out ih =>
    have non : 0 < rowCount a h (f i) := by
      have := rows (f i)
      rw [row_insert out,ite_eq_left rfl] at this
      omega
    obtain ⟨j,hj⟩ := card_pos.mp non
    obtain ⟨ja,same⟩ := mem_filter.mp hj
    have small (z : G) : rowCount t f z ≤ rowCount (a.erase j) h z := by
      have eq := row_insert (notMem_erase j a) h z
      rw [insert_erase ja,same] at eq
      have := rows z
      rw [row_insert out,eq] at this
      omega
    obtain ⟨b,sub,eq⟩ := ih small
    have no : j ∉ b := fun hit => notMem_erase _ _ (sub hit)
    exact ⟨insert j b,insert_subset ja (sub.trans (erase_subset ..)),
      by rw [sum_insert no,sum_insert out,same,eq]⟩

theorem Trim.copy (same : Trim f s h a C) (sub : t ⊆ s) (few : t.card ≤ C) :
    ∃ b ⊆ a, (∑ i ∈ b, h i) = ∑ i ∈ t, f i := by
  apply Census.copy
  intro z
  have one : rowCount t f z ≤ rowCount s f z := card_le_card (filter_subset_filter _ sub)
  have two : rowCount t f z ≤ C := (card_filter_le ..).trans few
  exact (le_min one two).trans ((same z).le.trans (min_le_left _ _))

theorem Agree.add (one : Agree w π L y z) (two : Agree w π L u v)
    (y0 : 0 ≤ w y) (z0 : 0 ≤ w z) (_u0 : 0 ≤ w u) (v0 : 0 ≤ w v) :
    Agree w π L (y+u) (z+v) := by
  refine ⟨by rw [map_add,map_add,one.1,two.1],?_⟩
  rw [map_add,map_add]
  have := one.2
  have := two.2
  omega

theorem agree_sum {g : ι → G} (each : ∀ i ∈ s, Agree w π L (f i) (g i))
    (pos : ∀ i ∈ s, 0 ≤ w (f i) ∧ 0 ≤ w (g i)) :
    Agree w π L (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact ⟨rfl,rfl⟩
  | @insert i s out ih =>
    have small := ih (fun j hj => each j (mem_insert_of_mem hj)) (fun j hj => pos j (mem_insert_of_mem hj))
    have a := pos i (mem_insert_self ..)
    rw [sum_insert out,sum_insert out]
    exact (each _ (mem_insert_self ..)).add small a.1 a.2
      (by rw [map_sum]; exact sum_nonneg fun j hj => (pos j (mem_insert_of_mem hj)).1)
      (by rw [map_sum]; exact sum_nonneg fun j hj => (pos j (mem_insert_of_mem hj)).2)

theorem Trim.below (same : Trim f s h a C) (cap : Cap Q d) (hp : 0 ≤ p)
    (pos : ∀ i ∈ s, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (enough : d ≤ C+1) (size : ((d:ℤ)-1)*p ≤ L)
    (eq : Agree w π L y z) (low : Below f s w π y) : Below h a w π z := by
  obtain ⟨u,sub,small,proj,amount⟩ := (below_short cap hp pos).mp low
  obtain ⟨b,ba,val⟩ := same.copy sub (by omega)
  refine ⟨b,ba,by rw [val,proj,eq.1],?_⟩
  rw [val]
  have := eq.2
  omega

theorem Trim.hit (same : Trim f s h a C) (cap : Cap Q d) (hp : 0 ≤ p)
    (pos : ∀ i ∈ s, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (more : ∀ i ∈ a, 0 ≤ w (h i) ∧ w (h i) ≤ p)
    (enough : d ≤ C+1) (size : ((d:ℤ)-1)*p ≤ L)
    (left : Full f s w π) (right : Full h a w π)
    (eq : Agree w π L y z)
    (rest : Agree w π L ((∑ i ∈ s, f i)-y) ((∑ i ∈ a, h i)-z)) :
    Hit f s y ↔ Hit h a z := by
  have back : Trim h a f s C := fun v => (same v).symm
  rw [left.iff,right.iff]
  exact ⟨fun e => ⟨same.below cap hp pos enough size eq e.1,same.below cap hp pos enough size rest e.2⟩,
    fun e => ⟨back.below cap hp more enough size ⟨eq.1.symm,eq.2.symm⟩ e.1,
      back.below cap hp more enough size ⟨rest.1.symm,rest.2.symm⟩ e.2⟩⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

variable {ι H : Type} [AddCommGroup H] {f h : ι → ℤ × H}
variable {A A' B : Finset ι} {g : ℤ × H} {d C : ℕ} {p L : ℤ}

def Regular (f : ι → ℤ × H) (A : Finset ι) (p : ℤ) : Prop :=
  ∀ i ∈ A, 0 ≤ (f i).1 ∧ (f i).1 ≤ p

theorem extract {G : Type} (f : ι → G) (s : Finset ι) (z : G) :
    ∃ b ⊆ s, (∀ i ∈ b, f i = z) ∧ b.card = rowCount s f z :=
  ⟨s.filter fun i => f i = z,filter_subset _ _,fun _ hi => (mem_filter.mp hi).2,rfl⟩

theorem Regular.full (ok : Regular f A p) (hp : 0 ≤ p) (cap : Cap H d)
    (pos : 0 < g.1) (many : (d:ℤ)*p ≤ (rowCount A f g:ℤ)+1) :
    Full f A (step H) (project g) := by
  obtain ⟨b,sub,same,size⟩ := extract f A g
  apply common pos cap hp
    (fun i hi => ⟨by have := (ok i hi).1; omega,(ok i hi).2⟩)
    same sub (by rwa [size])

theorem need_nonneg {u : Finset ι} (b : Balance f A B (step H)) (ub : u ⊆ B) :
    0 ≤ step H (need f u) := by
  rw [need,map_neg,map_sum]
  exact neg_nonneg.mpr (sum_nonpos fun i hi => (b.neg i (ub hi)).le)

theorem shape (bf : Balance f A B (step H)) (bh : Balance h A' B (step H))
    (ok : Regular f A p) (ok' : Regular h A' p) (hp : 0 ≤ p) (cap : Cap H d)
    (pos : 0 < g.1) (hi : g.1 ≤ p) (count : (d:ℤ)*p ≤ (C:ℤ)+1)
    (many : C ≤ rowCount A f g) (size : (C:ℤ)*p ≤ L) (same : Trim f A h A' C)
    (rows : ∀ i ∈ B, Agree (step H) (project g) L (-(f i)) (-(h i))) :
    ∀ t ⊆ B, Hit f A (need f t) ↔ Hit h A' (need h t) := by
  have back : C ≤ rowCount A' h g := by have := same g; omega
  have exact1 := ok.full hp cap pos (by omega)
  have exact2 := ok'.full hp cap pos (by omega)
  have enough : g.1.toNat*d ≤ C+1 := by
    have le := mul_le_mul_of_nonneg_left hi (show 0 ≤ (d:ℤ) by omega)
    rw [mul_comm] at le
    have eq : (g.1.toNat:ℤ) = g.1 := Int.toNat_of_nonneg pos.le
    have eq' : ((g.1.toNat*d:ℕ):ℤ) = g.1*d := by rw [Nat.cast_mul,eq]
    omega
  have cost := (mul_le_mul_of_nonneg_right (by omega : ((g.1.toNat*d:ℕ):ℤ)-1 ≤ C) hp).trans size
  have all (u : Finset ι) (sub : u ⊆ B) :
      Agree (step H) (project g) L (need f u) (need h u) := by
    rw [need,need,← sum_neg_distrib,← sum_neg_distrib]
    exact agree_sum (fun i hi => rows i (sub hi)) (fun i hi => by
      rw [map_neg,map_neg]
      exact ⟨neg_nonneg.mpr (bf.neg i (sub hi)).le,neg_nonneg.mpr (bh.neg i (sub hi)).le⟩)
  intro t sub
  apply same.hit (w := step H) (π := project g) (linear cap g pos) hp ok ok' enough cost exact1 exact2 (all t sub)
  rw [bf.other sub,bh.other sub]
  exact all _ sdiff_subset

theorem shape_atom (bf : Balance f A B (step H)) (bh : Balance h A' B (step H))
    (ok : Regular f A p) (ok' : Regular h A' p) (hp : 0 ≤ p) (cap : Cap H d)
    (pos : 0 < g.1) (hi : g.1 ≤ p) (count : (d:ℤ)*p ≤ (C:ℤ)+1)
    (many : C ≤ rowCount A f g) (size : (C:ℤ)*p ≤ L) (same : Trim f A h A' C)
    (rows : ∀ i ∈ B, Agree (step H) (project g) L (-(f i)) (-(h i))) :
    Atom f (A ∪ B) ↔ Atom h (A' ∪ B) := by
  have equiv := shape bf bh ok ok' hp cap pos hi count many size same rows
  rw [bf.atom,bh.atom]
  exact ⟨fun l t sub hit => l t sub ((equiv t sub).mpr hit),
    fun r t sub hit => r t sub ((equiv t sub).mp hit)⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {A B T t : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {p L : ℤ} {d : ℕ} {u v y : G}

def Lands (f : ι → G) (A : Finset ι) (π : G →+ Q) (q : Q) : Prop :=
  ∃ r ⊆ A, π (∑ i ∈ r, f i) = q

theorem Lands.low (h : Lands f A π (π y)) (cap : Cap Q d) (hp : 0 ≤ p)
    (ok : ∀ i ∈ A, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (large : ((d:ℤ)-1)*p ≤ w y) : Below f A w π y := by
  obtain ⟨r,ra,proj⟩ := h
  have start : Below f A w π (∑ i ∈ r, f i) := ⟨r,ra,rfl,le_rfl⟩
  obtain ⟨a,sub,free,eq,_⟩ := start.shrink (fun i hi => (ok i hi).1)
  exact ⟨a,sub,eq.trans proj,(cost_le cap hp (fun i hi => (ok i (sub hi)).2) free).trans large⟩

theorem Lands.hit (h : Lands f A π (π y)) (full : Full f A w π) (cap : Cap Q d)
    (hp : 0 ≤ p) (ok : ∀ i ∈ A, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (left : ((d:ℤ)-1)*p ≤ w y) (right : ((d:ℤ)-1)*p ≤ w ((∑ i ∈ A, f i)-y)) :
    Hit f A y := by
  apply full _ (h.low cap hp ok left)
  obtain ⟨a,sub,eq⟩ := h
  have back : Lands f A π (π ((∑ i ∈ A, f i)-y)) :=
    ⟨A \ a,sdiff_subset,by rw [rest sub,map_sub,map_sub,eq]⟩
  exact back.low cap hp ok right

theorem lands_diff (cap : Cap Q d) (one : 0 < rowCount A f u)
    (many : d ≤ rowCount A f v + 1) : Lands f A π (π u-π v) := by
  by_cases same : u = v
  · exact ⟨∅,empty_subset _,by rw [same,sub_self,sum_empty,map_zero]⟩
  obtain ⟨i,hi⟩ := card_pos.mp one
  obtain ⟨ia,fu⟩ := mem_filter.mp hi
  obtain ⟨b,ba,values,size⟩ := extract f A v
  obtain ⟨r,_,a⟩ := has_zero cap (s := range d) (by simp) (fun _ => π v)
  have short := cap _ _ _ a
  have live := card_pos.mpr a.nonempty
  obtain ⟨s,sb,n⟩ := exists_subset_card_eq (show r.card-1 ≤ b.card by omega)
  have out : i ∉ s := fun m => same (fu.symm.trans (values i (sb m)))
  have zero := a.zero
  rw [sum_const,show r.card = s.card+1 by omega,succ_nsmul] at zero
  refine ⟨insert i s,insert_subset ia (sb.trans ba),?_⟩
  rw [sum_insert out,fu,sum_eq_card_nsmul (fun j hj => values _ (sb hj)),map_add,
    map_nsmul,eq_neg_of_add_eq_zero_left zero,sub_eq_add_neg]

theorem need_large (bal : Balance f A B w) (tb : t ⊆ B) {i : ι} (inside : i ∈ t)
    (big : L ≤ -w (f i)) : L ≤ w (need f t) := by
  rw [need,map_neg,map_sum,← sum_neg_distrib]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => -w (f j))
    (singleton_subset_iff.mpr inside) (fun j hj _ => neg_nonneg.mpr (bal.neg j (tb hj)).le)
  rw [sum_singleton] at h
  exact big.trans h

theorem forbid (bal : Balance f A B w) (atom : Atom f (A ∪ B)) (full : Full f A w π)
    (cap : Cap Q d) (hp : 0 ≤ p) (ok : ∀ i ∈ A, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (tb : T ⊆ B) (large : ∀ i ∈ T, ((d:ℤ)-1)*p ≤ -w (f i))
    (sub : t ⊆ T) (live : t.Nonempty) {j : ι} (has : j ∈ T) (out : j ∉ t) :
    ¬ Lands f A π (π (need f t)) := by
  intro h
  obtain ⟨i,hi⟩ := live
  have a := need_large bal (sub.trans tb) hi (large i (sub hi))
  have b := need_large bal (show B \ t ⊆ B from sdiff_subset) (mem_sdiff.mpr ⟨tb has,out⟩) (large j has)
  rw [← bal.other (sub.trans tb)] at b
  rcases bal.atom.mp atom _ (sub.trans tb) (h.hit full cap hp ok a b) with e|e
  · exact notMem_empty i (e ▸ hi)
  exact out (e.symm ▸ tb has)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber QuotaPlane

namespace QuotaMoves.Census

noncomputable section

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {S : Finset G} {T : Finset ι} {π : G →+ Q} {F : ι → Finset ι}

def Apart (f : ι → G) (T : Finset ι) (S : Finset G) (π : G →+ Q) : Prop :=
  ∀ t ⊆ T, t.Nonempty → ∀ j ∈ T, j ∉ t →
    ∀ u ∈ S, ∀ v ∈ S, π (need f t) ≠ π u-π v

theorem Apart.before (away : Apart f T S π) (pre : Before T F)
    {i j : ι} (hi : i ∈ T) (hj : j ∈ T) {u v : G} (hu : u ∈ S) (hv : v ∈ S)
    (sub : insert i (F i) ⊆ F j) :
    π u + π (need f (F i)) ≠ π v + π (need f (F j)) := by
  intro same
  have small : F i ⊆ F j := (subset_insert ..).trans sub
  have has : i ∈ F j \ F i := mem_sdiff.mpr ⟨sub (mem_insert_self ..),pre.miss i hi⟩
  apply away (F j \ F i) (sdiff_subset.trans (pre.sub _ hj)) ⟨i,has⟩ j hj
    (fun hit => pre.miss j hj (mem_sdiff.mp hit).1) u hu v hv
  have e : need f (F j \ F i) = need f (F j)-need f (F i) := by
    rw [need,need,need,rest small]; abel
  rw [e,map_sub,sub_eq_sub_iff_add_eq_add]
  exact (add_comm ..).trans same.symm

theorem Apart.distinct (away : Apart f T S π) (pre : Before T F)
    {i j : ι} (hi : i ∈ T) (hj : j ∈ T) {u v : G} (hu : u ∈ S) (hv : v ∈ S)
    (same : π u + π (need f (F i)) = π v + π (need f (F j))) :
    i = j ∧ π u = π v := by
  have eq : i = j := by
    by_contra ne
    rcases pre.chain _ hi _ hj ne with sub|sub
    · exact away.before pre hi hj hu hv sub same
    exact away.before pre hj hi hv hu sub same.symm
  subst j
  exact ⟨rfl,add_right_cancel same⟩

variable {z : ι → ℤ × H} {U : Finset (ℤ × H)} {g : ℤ × H}
variable {ρ : ℤ × H →+ Q} {p : ℤ}

theorem band_eq (ax : Axis (step H) g ρ) {u v : ℤ × H}
    (same : u.1 / g.1 = v.1 / g.1) (eq : ρ u = ρ v) : u = v := by
  have pos : 0 < g.1 := ax.pos
  have each (a : ℤ) : a / g.1 * g.1 ≤ a ∧ a < a / g.1 * g.1 + g.1 := by
    have e := Int.emod_add_mul_ediv a g.1
    rw [mul_comm] at e
    have lo := Int.emod_nonneg a pos.ne'
    have hi := Int.emod_lt_of_pos a pos
    omega
  have one := each u.1
  rw [same] at one
  exact ax.window_unique one.1 one.2 (each v.1).1 (each v.1).2 eq

theorem Apart.grid [Fintype H] (away : Apart z T U ρ) (ax : Axis (step H) g ρ)
    (onto : Function.Surjective ρ) (hp : 0 ≤ p)
    (band : ∀ u ∈ U, g.1 ≤ u.1 ∧ u.1 ≤ p) :
    (U.card:ℤ)*T.card ≤ p*Fintype.card H := by
  obtain ⟨F,pre⟩ := before_exists T
  obtain ⟨inst,size⟩ := ax.size onto
  have pos : 0 < g.1 := ax.pos
  let code := fun c : (ℤ × H) × ι =>
    (c.1.1/g.1, ρ c.1 + ρ (need z (F c.2)))
  have inj : Set.InjOn code ((U ×ˢ T : Finset _) : Set _) := by
    rintro ⟨u,i⟩ hi ⟨v,j⟩ hj same
    obtain ⟨ui,it⟩ := mem_product.mp hi
    obtain ⟨vj,jt⟩ := mem_product.mp hj
    have eq := Prod.mk.inj same
    obtain ⟨indices,proj⟩ := away.distinct pre it jt ui vj eq.2
    exact Prod.ext (band_eq ax eq.1 proj) indices
  have fits : (U ×ˢ T).card ≤ (Icc (1:ℤ) (p/g.1) ×ˢ (univ : Finset Q)).card := by
    apply card_le_card_of_injOn code _ inj
    intro t ht
    obtain ⟨lo,hi⟩ := band t.1 (mem_product.mp ht).1
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_univ _⟩
    · exact (Int.le_ediv_iff_mul_le pos).mpr (by rwa [one_mul])
    exact (Int.le_ediv_iff_mul_le pos).mpr ((Int.ediv_mul_le _ pos.ne').trans hi)
  rw [card_product,card_product,card_univ,Int.card_Icc] at fits
  have nonneg : 0 ≤ p/g.1 := (Int.le_ediv_iff_mul_le pos).mpr (by rwa [zero_mul])
  have le := Int.ofNat_le.mpr fits
  rw [Nat.cast_mul,Nat.cast_mul,show p/g.1 + 1 - 1 = p/g.1 by omega,
    Int.toNat_of_nonneg nonneg,size,← mul_assoc] at le
  exact le.trans (mul_le_mul_of_nonneg_right (Int.ediv_mul_le _ pos.ne') (by omega))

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
variable {f : ι → G} {A B T : Finset ι} {S : Finset G}
variable {π : G →+ Q} {w : G →+ ℤ} {p : ℤ} {d C : ℕ}

theorem apart (bal : Balance f A B w) (atom : Atom f (A ∪ B)) (full : Full f A w π)
    (cap : Cap Q d) (hp : 0 ≤ p) (ok : ∀ i ∈ A, 0 ≤ w (f i) ∧ w (f i) ≤ p)
    (tb : T ⊆ B) (large : ∀ i ∈ T, ((d:ℤ)-1)*p ≤ -w (f i))
    (many : ∀ u ∈ S, 0 < rowCount A f u ∧ d ≤ rowCount A f u+1) :
    Apart f T S π := by
  intro t sub live j hj out u hu v hv eq
  apply forbid bal atom full cap hp ok tb large sub live hj out
  rw [eq]
  exact lands_diff cap (many u hu).1 (many v hv).2

theorem area [Fintype H] {z : ι → ℤ × H} {U : Finset (ℤ × H)}
    (bal : Balance z A B (step H)) (atom : Atom z (A ∪ B))
    (hp : 0 ≤ p) (ok : Regular z A p) (cap : Cap H d)
    (hc : 0 < C) (count : (d:ℤ)*p ≤ (C:ℤ)+1)
    (tb : T ⊆ B) (large : ∀ i ∈ T, (C:ℤ)*p ≤ -(z i).1)
    (many : ∀ u ∈ U, C ≤ rowCount A z u) :
    (U.card:ℤ)*T.card ≤ p*Fintype.card H := by
  rcases U.eq_empty_or_nonempty with empty|live
  · rw [empty,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg hp (by omega)
  obtain ⟨g,gu,least⟩ := exists_min_image U Prod.fst live
  have bounds (u : ℤ × H) (hu : u ∈ U) : 0 < u.1 ∧ u.1 ≤ p := by
    obtain ⟨a,sub,same,size⟩ := extract z A u
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.card by have := many u hu; omega)
    rw [← same i hi]
    exact ⟨bal.pos i (sub hi),(ok i (sub hi)).2⟩
  obtain ⟨pos,top⟩ := bounds g gu
  have full := ok.full hp cap pos (by have := many g gu; omega)
  have limit : g.1.toNat*d ≤ C+1 := by
    have le := mul_le_mul_of_nonneg_left top (show 0 ≤ (d:ℤ) by omega)
    rw [mul_comm] at le
    have eq : ((g.1.toNat*d:ℕ):ℤ) = g.1*d := by
      rw [Nat.cast_mul,Int.toNat_of_nonneg pos.le]
    omega
  have gap := mul_le_mul_of_nonneg_right (by omega : ((g.1.toNat*d:ℕ):ℤ)-1 ≤ C) hp
  have clear : Apart z T U (project g) := apart (d := g.1.toNat*d) bal atom full (linear cap g pos) hp ok tb
    (fun i hi => gap.trans (large i hi)) (fun u hu => by have := many u hu; omega)
  exact clear.grid (line pos) (surject g) hp (fun u hu => ⟨least u hu,(bounds u hu).2⟩)

theorem dimension {a k N : ℤ} (ha : 1 ≤ a) (hk : 1 ≤ k) (bound : a*k ≤ N) :
    a+k-1 ≤ N ∧ (a+k-1 = N → (a = N ∧ k = 1) ∨ (a = 1 ∧ k = N)) := by
  have le : a+k-1 ≤ a*k := by nlinarith
  refine ⟨le.trans bound,?_⟩
  intro eq
  by_cases lone : a = 1
  · exact Or.inr ⟨lone,by omega⟩
  have last : k = 1 := by
    by_contra ne
    have := mul_pos (by omega : 0 < a-1) (by omega : 0 < k-1)
    linarith
  exact Or.inl ⟨by omega,last⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {w : G →+ ℤ}
variable {S : Finset G} {L r : ℤ} {k : ℕ} {β : G} {test : Multiset G → Prop}

def Windows (w : G →+ ℤ) : Prop :=
  ∀ R : ℤ, {z : G | 1 ≤ w z ∧ w z ≤ R}.Finite

theorem step_windows [Fintype H] : Windows (Tail.step H) := by
  intro R
  exact ((Icc (1:ℤ) R ×ˢ (univ : Finset H)).finite_toSet).subset
    (fun z hz => mem_product.mpr ⟨mem_Icc.mpr hz,mem_univ _⟩)

def bags {α : Type} (U : Finset α) (n : ℕ) : Finset (Multiset α) :=
  (n • U.val).powerset.toFinset

theorem mem_bags {α : Type} {U : Finset α} {n : ℕ} {s : Multiset α}
    (sub : ∀ z ∈ s, z ∈ U) (size : s.card ≤ n) : s ∈ bags U n := by
  rw [bags,Multiset.mem_toFinset,Multiset.mem_powerset,Multiset.le_iff_count]
  intro z
  rw [Multiset.count_nsmul]
  by_cases hit : z ∈ s
  · have e : 0 < U.val.count z := Multiset.count_pos.mpr (sub z hit)
    exact ((Multiset.count_le_card _ _).trans size).trans (Nat.le_mul_of_pos_right _ e)
  rw [Multiset.count_eq_zero.mpr hit]
  omega

theorem bag_weight (w : G →+ ℤ) (a : Multiset G) {l u : ℤ}
    (ok : ∀ z ∈ a, l ≤ w z ∧ w z ≤ u) :
    (a.card:ℤ)*l ≤ w a.sum ∧ w a.sum ≤ (a.card:ℤ)*u := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons x a ih =>
    have lo := ok x (Multiset.mem_cons_self ..)
    have prev := ih (fun z hz => ok z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul,one_mul,
      Multiset.sum_cons,map_add]
    omega

theorem bag_positive (w : G →+ ℤ) (a : Multiset G) (pos : ∀ z ∈ a, 0 < w z) :
    (a.card:ℤ) ≤ w a.sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons x a ih =>
    have lo := pos x (Multiset.mem_cons_self ..)
    have prev := ih (fun z hz => pos z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.sum_cons,map_add]
    omega

def sectionSet (w : G →+ ℤ) (S : Finset G) (L : ℤ) (k : ℕ) (β : G)
    (test : Multiset G → Prop) (r : ℤ) : Set (Multiset G × Multiset G) :=
  {t | (∀ z ∈ t.1, z ∈ S) ∧ (∀ z ∈ t.2, L ≤ w z ∧ w z ≤ r) ∧
    t.2.card = k ∧ test t.2 ∧ β+t.1.sum = t.2.sum}

def count (w : G →+ ℤ) (S : Finset G) (L : ℤ) (k : ℕ) (β : G)
    (test : Multiset G → Prop) (r : ℤ) : ℤ :=
  (sectionSet w S L k β test r).ncard

theorem section_finite (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (k : ℕ) (β : G) (test : Multiset G → Prop) (r : ℤ) :
    (sectionSet w S L k β test r).Finite := by
  let U := (finite r).toFinset
  apply ((bags S ((k:ℤ)*r-w β).toNat ×ˢ bags U k).finite_toSet).subset
  rintro ⟨a,b⟩ ⟨sub,inside,size,_,eq⟩
  change (∀ z ∈ a, z ∈ S) at sub
  change (∀ z ∈ b, L ≤ w z ∧ w z ≤ r) at inside
  change b.card = k at size
  change β+a.sum = b.sum at eq
  have bound := (bag_weight w b inside).2
  rw [size,← eq,map_add] at bound
  have lower := bag_positive w a (fun z hz => pos z (sub z hz))
  refine mem_product.mpr ⟨mem_bags (s := a) sub (by omega),mem_bags ?_ size.le⟩
  intro z hz
  exact (Set.Finite.mem_toFinset _).mpr ⟨hl.trans (inside z hz).1,(inside z hz).2⟩

theorem partition {α ι : Type} {s : Set α} (finite : s.Finite) (key : α → ι)
    (U : Finset ι) (all' : ∀ z ∈ s, key z ∈ U) :
    (s.ncard:ℤ) = ∑ i ∈ U, ({z ∈ s | key z = i}.ncard:ℤ) := by
  rw [Set.ncard_eq_toFinset_card _ finite]
  have eq := card_eq_sum_card_fiberwise (s := finite.toFinset) (t := U) (f := key)
    (fun _ h => all' _ (finite.mem_toFinset.mp h))
  rw [eq,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have e : {z ∈ s | key z = i} = ↑(finite.toFinset.filter fun z => key z = i) := by
    ext; simp
  rw [e,Set.ncard_coe_finset]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G : Type} [AddCommGroup G] {w : G →+ ℤ} {a b c : Multiset G}
variable {L D r : ℤ} {δ : G} {k : ℕ}

def move (δ : G) (b : Multiset G) := b.map (fun y => y+δ)

def Inside (w : G →+ ℤ) (L r : ℤ) (b : Multiset G) : Prop :=
  ∀ z ∈ b, L ≤ w z ∧ w z ≤ r

def slice (w : G →+ ℤ) (m : ℤ) (b : Multiset G) := b.filter fun y => w y < m

theorem move_size (δ : G) (b : Multiset G) : (move δ b).card = b.card :=
  Multiset.card_map _ _

theorem move_sum (δ : G) (b : Multiset G) : (move δ b).sum = b.sum + b.card • δ := by
  unfold move
  change (b.map (fun i => id i + Function.const G δ i)).sum = _
  rw [Multiset.sum_map_add (f := id) (g := Function.const G δ),Multiset.map_id,Multiset.map_const,
    Multiset.sum_replicate]

theorem move_inj (δ : G) : Function.Injective (move δ) :=
  Multiset.map_injective (fun _ _ eq => add_right_cancel eq)

theorem move_back (δ : G) (b : Multiset G) : move δ (move (-δ) b) = b := by
  unfold move
  rw [Multiset.map_map,show (fun y => y+δ) ∘ (fun y => y+ -δ) = id from
    funext fun y => neg_add_cancel_right y δ,Multiset.map_id]

theorem Inside.move (h : Inside w L r b) (δ : G) :
    Inside w (L+w δ) (r+w δ) (Census.move δ b) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
  rw [map_add]
  have := h x hx
  omega

theorem Inside.add (one : Inside w L r a) (two : Inside w L r b) :
    Inside w L r (a+b) := fun z hz => (Multiset.mem_add.mp hz).elim (one z) (two z)

theorem Inside.slice (h : Inside w L r b) (m : ℤ) :
    Inside w L (m-1) (Census.slice w m b) := by
  intro z hz
  obtain ⟨mem,lt⟩ := Multiset.mem_filter.mp hz
  exact ⟨(h z mem).1,by omega⟩

theorem slice_append (low : Inside w L (L+D-1) c) (high : Inside w L r b) (step : w δ = D) :
    slice w (L+D) (c+move δ b) = c := by
  unfold slice
  rw [Multiset.filter_add,Multiset.filter_eq_self.mpr
    (fun z hz => show w z < L+D by have := low z hz; omega),
    Multiset.filter_eq_nil.mpr (fun z hz => show ¬w z < L+D by
      have := high.move δ z hz; omega),add_zero]

theorem Inside.split (h : Inside w L (r+D) a) (step : w δ = D) :
    ∃ b, Inside w L r b ∧ a = Census.slice w (L+D) a + Census.move δ b := by
  let u := a.filter fun z => ¬ w z < L+D
  refine ⟨Census.move (-δ) u,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨ha,hi⟩ := Multiset.mem_filter.mp hx
    have := h x ha
    rw [map_add,map_neg]
    omega
  rw [move_back]
  exact (Multiset.filter_add_not _ a).symm

def windows (finite : Windows w) (L D : ℤ) (k : ℕ) : Finset (Multiset G) :=
  (bags (finite (L+D-1)).toFinset k).filter (fun b => Inside w L (L+D-1) b ∧ b.card ≤ k)

theorem mem_windows (finite : Windows w) (hl : 1 ≤ L) :
    c ∈ windows finite L D k ↔ Inside w L (L+D-1) c ∧ c.card ≤ k := by
  rw [windows,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_bags ?_ h.2,h⟩⟩
  intro z hz
  exact (Set.Finite.mem_toFinset _).mpr ⟨hl.trans (h.1 z hz).1,(h.1 z hz).2⟩

theorem zero_window (finite : Windows w) (hl : 1 ≤ L) (D : ℤ) (k : ℕ) :
    0 ∈ windows finite L D k := by
  rw [mem_windows finite hl]
  exact ⟨fun _ h => (Multiset.notMem_zero _ h).elim,by simp⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G : Type} [AddCommGroup G] {w : G →+ ℤ} {S : Finset G}
variable {L r : ℤ} {k n j : ℕ} {β g : G} {test : Multiset G → Prop}

omit [AddCommGroup G] in
theorem remove_copies {a : Multiset G} (le : j ≤ a.count g) :
    ∃ b, a = b + Multiset.replicate j g ∧ b.count g+j = a.count g := by
  have sub : Multiset.replicate j g ≤ a := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_replicate]
    split
    · subst z; exact le
    omega
  obtain ⟨b,eq⟩ := Multiset.le_iff_exists_add.mp sub
  rw [add_comm] at eq
  exact ⟨b,eq,by rw [eq,Multiset.count_add,Multiset.count_replicate,ite_eq_left rfl]⟩

theorem count_row (hg : g ∈ S) (le : j ≤ n) :
    count w (if j = n then S else S.erase g) L k (β+j • g) test r =
      ({t ∈ sectionSet w S L k β test r | min n (t.1.count g) = j}.ncard:ℤ) := by
  unfold count
  apply congrArg (Nat.cast : ℕ → ℤ)
  apply Set.ncard_congr (fun t _ => (t.1+Multiset.replicate j g,t.2))
  · rintro ⟨a,b⟩ ⟨sub,inside,num,good,eq⟩
    change ∀ z ∈ a, z ∈ (if j = n then S else S.erase g) at sub
    change β + j • g + a.sum = b.sum at eq
    refine ⟨⟨?_,inside,num,good,?_⟩,?_⟩
    · intro z hz
      rcases Multiset.mem_add.mp hz with left|right
      · specialize sub z left
        split at sub
        · exact sub
        exact (mem_erase.mp sub).2
      exact (Multiset.mem_replicate.mp right).2.symm ▸ hg
    · change β+(a+Multiset.replicate j g).sum = b.sum
      rw [Multiset.sum_add,Multiset.sum_replicate,← eq]
      abel
    change min n ((a+Multiset.replicate j g).count g) = j
    rw [Multiset.count_add,Multiset.count_replicate,ite_eq_left rfl]
    by_cases full : j = n
    · omega
    rw [ite_eq_right full] at sub
    have off := Multiset.count_eq_zero.mpr (show g ∉ a from fun hit => notMem_erase _ _ (sub g hit))
    omega
  · rintro ⟨a,b⟩ ⟨u,v⟩ _ _ eq
    have parts := Prod.mk.inj eq
    exact Prod.ext (add_right_cancel parts.1) parts.2
  rintro ⟨a,b⟩ ⟨⟨sub,inside,num,good,eq⟩,value⟩
  change ∀ z ∈ a, z ∈ S at sub
  change β+a.sum = b.sum at eq
  change min n (a.count g) = j at value
  obtain ⟨u,e,t⟩ := remove_copies (by omega : j ≤ a.count g)
  rw [e,Multiset.sum_add,Multiset.sum_replicate] at eq
  refine ⟨(u,b),⟨?_,inside,num,good,?_⟩,Prod.ext e.symm rfl⟩
  · intro z hz
    have mem := sub z (by rw [e]; exact Multiset.mem_add.mpr (Or.inl hz))
    split
    · exact mem
    refine mem_erase.mpr ⟨?_,mem⟩
    intro same
    subst z
    have pos : 0 < u.count g := Multiset.count_pos.mpr hz
    omega
  change β+j • g+u.sum = b.sum
  rw [← eq]
  abel

theorem split_positive (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hg : g ∈ S) (n k : ℕ) (β : G) (test : Multiset G → Prop) (r : ℤ) :
    count w S L k β test r =
      count w S L k (β+n • g) test r +
        ∑ j ∈ range n, count w (S.erase g) L k (β+j • g) test r := by
  have e := partition (section_finite finite pos hl k β test r) (fun t => min n (t.1.count g))
    (range (n+1)) (fun _ _ => mem_range.mpr (by omega))
  rw [sum_range_succ,add_comm] at e
  unfold count
  rw [e]
  apply congrArg₂ (· + ·)
  · simpa only [ite_true,eq_self,count] using
      (count_row (w := w) (L := L) (k := k) (β := β) (test := test) (r := r) hg (le_refl n)).symm
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  simpa only [ite_eq_right lt.ne,count] using
    (count_row (w := w) (L := L) (k := k) (β := β) (test := test) (r := r) hg lt.le).symm

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G : Type} [AddCommGroup G] {w : G →+ ℤ} {S : Finset G}
variable {L D r R : ℤ} {k q : ℕ} {β δ g : G} {test : Multiset G → Prop}

def Above (w : G →+ ℤ) (L : ℤ) (b : Multiset G) := ∀ z ∈ b, L ≤ w z

def Moves (w : G →+ ℤ) (L : ℤ) (test : Multiset G → Prop) (δ : G) : Prop :=
  ∀ a b, Above w L a → Above w L b → (test (a+move δ b) ↔ test (a+b))

def Periodic (w : G →+ ℤ) (S : Finset G) (L D : ℤ) (test : Multiset G → Prop) : Prop :=
  ∀ z ∈ S, ∃ q : ℕ, w (q • z) = D ∧ Moves w L test (q • z)

theorem Inside.above {b : Multiset G} (h : Inside w L r b) : Above w L b :=
  fun z hz => (h z hz).1

theorem Periodic.fix {c : Multiset G} (per : Periodic w S L D test) (low : Above w L c) :
    Periodic w S L D (fun b => test (c+b)) := by
  intro z hz
  obtain ⟨t,step,ok⟩ := per z hz
  refine ⟨t,step,?_⟩
  intro a b ha hb
  dsimp only
  rw [← add_assoc,← add_assoc]
  exact ok _ _ (fun z hz => (Multiset.mem_add.mp hz).elim (low z) (ha z)) hb

def cutCount (w : G →+ ℤ) (S : Finset G) (L : ℤ) (k : ℕ) (β : G)
    (test : Multiset G → Prop) (δ : G) (c : Multiset G) (r : ℤ) :=
  count w S L (k-c.card) (β-c.sum-(k-c.card) • δ) (fun b => test (c+b)) r

theorem count_column {c : Multiset G} (low : Inside w L (L+D-1) c) (le : c.card ≤ k)
    (step : w δ = D) (positive : 0 ≤ D) (top : L-1 ≤ r) (ok : Moves w L test δ) :
    cutCount w S L k β test δ c r =
      ({t ∈ sectionSet w S L k β test (r+D) | slice w (L+D) t.2 = c}.ncard:ℤ) := by
  unfold cutCount count
  apply congrArg (Nat.cast : ℕ → ℤ)
  apply Set.ncard_congr (fun t _ => (t.1,c+move δ t.2))
  · rintro ⟨a,b⟩ ⟨sub,inside,num,good,eq⟩
    change Inside w L r b at inside
    change b.card = k-c.card at num
    change β-c.sum-(k-c.card) • δ+a.sum = b.sum at eq
    refine ⟨⟨sub,?_,?_,(ok _ _ low.above inside.above).mpr good,?_⟩,
      slice_append low inside step⟩
    · intro z hz
      rcases Multiset.mem_add.mp hz with left|right
      · have := low z left; omega
      have := inside.move δ z right
      omega
    · change (c+move δ b).card = k
      rw [Multiset.card_add,move_size,num,Nat.add_sub_of_le le]
    change β+a.sum = (c+move δ b).sum
    rw [Multiset.sum_add,move_sum,num,← eq]
    abel
  · rintro ⟨a,b⟩ ⟨u,v⟩ _ _ eq
    have parts := Prod.mk.inj eq
    exact Prod.ext parts.1 (move_inj δ (add_left_cancel parts.2))
  rintro ⟨a,b⟩ ⟨⟨sub,inside,num,good,eq⟩,value⟩
  change Inside w L (r+D) b at inside
  change b.card = k at num
  change test b at good
  change β+a.sum = b.sum at eq
  change slice w (L+D) b = c at value
  obtain ⟨u,ui,e⟩ := inside.split step
  rw [value] at e
  rw [e,Multiset.card_add,move_size] at num
  rw [e] at good
  rw [e,Multiset.sum_add,move_sum] at eq
  have size : u.card = k-c.card := by omega
  refine ⟨(a,u),⟨sub,ui,size,(ok _ _ low.above ui.above).mp good,?_⟩,Prod.ext rfl e.symm⟩
  change β-c.sum-(k-c.card) • δ+a.sum = u.sum
  rw [← size,show β = c.sum+(u.sum+u.card • δ)-a.sum from eq_sub_of_add_eq eq]
  abel

theorem split_negative (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (step : w δ = D) (positive : 0 ≤ D) (top : L-1 ≤ r) (ok : Moves w L test δ)
    (k : ℕ) (β : G) :
    count w S L k β test (r+D) = count w S L k (β-k • δ) test r +
      ∑ c ∈ (windows finite L D k).erase 0, cutCount w S L k β test δ c r := by
  have e := partition (section_finite finite pos hl k β test (r+D))
    (fun t => slice w (L+D) t.2) (windows finite L D k) (by
      rintro ⟨a,b⟩ ⟨_,inside,num,_⟩
      change Inside w L (r+D) b at inside
      change b.card = k at num
      rw [mem_windows finite hl]
      exact ⟨inside.slice _,(Multiset.card_le_card (Multiset.filter_le _ b)).trans num.le⟩)
  have combined : count w S L k β test (r+D) =
      ∑ c ∈ windows finite L D k, cutCount w S L k β test δ c r := by
    unfold count
    rw [e]
    apply sum_congr rfl
    intro c hc
    obtain ⟨low,le⟩ := (mem_windows finite hl).mp hc
    exact (count_column low le step positive top ok).symm
  rw [combined,← add_sum_erase _ _ (zero_window finite hl D k)]
  simp only [cutCount,Multiset.card_zero,Multiset.sum_zero,sub_zero,Nat.sub_zero,zero_add]

theorem recurrence (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (hg : g ∈ S) (step : w (q • g) = D) (positive : 0 ≤ D) (top : L-1 ≤ r)
    (ok : Moves w L test (q • g)) (k : ℕ) (β : G) :
    count w S L k β test (r+D) - count w S L k β test r =
      (∑ j ∈ range (k*q), count w (S.erase g) L k (β-k • (q • g)+j • g) test r) +
      ∑ c ∈ (windows finite L D k).erase 0, cutCount w S L k β test (q • g) c r := by
  rw [split_negative finite pos hl step positive top ok k β,
    split_positive finite pos hl hg (k*q) k (β-k • (q • g)) test r,
    mul_smul,sub_add_cancel]
  abel

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G : Type} [AddCommGroup G] {w : G →+ ℤ} {S : Finset G}
variable {L D r R : ℤ} {k q : ℕ} {β δ g : G} {test : Multiset G → Prop}

variable {f h : ℤ → ℤ} {n m : ℕ}

def diff (D : ℤ) (f : ℤ → ℤ) (r : ℤ) := f (r+D)-f r

def Vanish (R D : ℤ) : ℕ → (ℤ → ℤ) → Prop
  | 0, f => ∀ r ≥ R, f r = 0
  | n+1, f => Vanish R D n (diff D f)

theorem Vanish.up (ok : Vanish R D n f) (pos : 0 ≤ D) : Vanish R D (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [Vanish,Vanish]
    rw [Vanish] at ok
    intro r hr
    rw [diff,ok _ (by omega),ok _ hr,sub_self]
  | succ n ih => exact ih ok

theorem Vanish.mono (ok : Vanish R D n f) (pos : 0 ≤ D) (le : n ≤ m) : Vanish R D m f := by
  induction m, le using Nat.le_induction with
  | base => exact ok
  | succ n _ ih => exact ih.up pos

theorem Vanish.congr (ok : Vanish R D n f) (pos : 0 ≤ D)
    (eq : ∀ r ≥ R, f r = h r) : Vanish R D n h := by
  induction n generalizing f h with
  | zero =>
    rw [Vanish] at *
    exact fun r hr => (eq r hr).symm.trans (ok r hr)
  | succ n ih =>
    rw [Vanish] at ok ⊢
    apply ih ok
    intro r hr
    rw [diff,diff,eq _ hr,eq _ (by omega)]

theorem Vanish.add (one : Vanish R D n f) (two : Vanish R D n h) :
    Vanish R D n (fun r => f r + h r) := by
  induction n generalizing f h with
  | zero =>
    rw [Vanish] at one two ⊢
    intro r hr
    rw [one r hr,two r hr,zero_add]
  | succ n ih =>
    rw [Vanish] at one two ⊢
    rw [show diff D (fun r => f r + h r) = fun r => diff D f r + diff D h r by
      funext r; simp only [diff]; abel]
    exact ih one two

theorem zero_vanish (pos : 0 ≤ D) (R : ℤ) (n : ℕ) : Vanish R D n (fun _ => 0) :=
  Vanish.mono (n := 0) (by rw [Vanish]; exact fun _ _ => rfl) pos (Nat.zero_le n)

theorem sum_vanish {α : Type} {U : Finset α} {F : α → ℤ → ℤ}
    (pos : 0 ≤ D) (ok : ∀ i ∈ U, Vanish R D n (F i)) :
    Vanish R D n (fun r => ∑ i ∈ U, F i r) := by
  induction U using Finset.induction_on with
  | empty => simpa using zero_vanish pos R n
  | @insert i U out ih =>
    simp only [sum_insert out]
    exact (ok i (mem_insert_self ..)).add (ih fun j hj => ok j (mem_insert_of_mem hj))

theorem constant_vanish (pos : 0 ≤ D) (live : 1 ≤ n) (eq : ∀ r ≥ R, f (r+D) = f r) :
    Vanish R D n f := by
  apply Vanish.mono _ pos live
  rw [Vanish,Vanish]
  exact fun r hr => sub_eq_zero.mpr (eq r hr)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G : Type} [AddCommGroup G] {w : G →+ ℤ} {S : Finset G}
variable {L D r R : ℤ} {k q : ℕ} {β δ g : G} {test : Multiset G → Prop}

theorem fixed_negatives (w : G →+ ℤ) (S : Finset G) (L : ℤ) (β : G)
    (test : Multiset G → Prop) (r R : ℤ) :
    count w S L 0 β test r = count w S L 0 β test R := by
  have change_bound (r R : ℤ) : sectionSet w S L 0 β test r ⊆ sectionSet w S L 0 β test R := by
    rintro ⟨a,b⟩ ⟨sub,_,num,ok,eq⟩
    change b.card = 0 at num
    have empty := Multiset.card_eq_zero.mp num
    subst b
    exact ⟨sub,fun _ h => (Multiset.notMem_zero _ h).elim,rfl,ok,eq⟩
  rw [count,count,Set.Subset.antisymm (change_bound r R) (change_bound R r)]

theorem part_cost {b : Multiset G} (ok : Above w L b) (hl : 1 ≤ L)
    {v : G} (mem : v ∈ b) : w v ≤ w b.sum := by
  obtain ⟨a,he⟩ := Multiset.exists_cons_of_mem mem
  subst b
  have bound := bag_positive w a (fun z hz =>
    lt_of_lt_of_le (by omega : 0 < L) (ok z (Multiset.mem_cons_of_mem hz)))
  rw [Multiset.sum_cons,map_add]
  omega

theorem fixed_positives (hl : 1 ≤ L) (k : ℕ) (test : Multiset G → Prop)
    (lo : w β ≤ r) (hi : w β ≤ R) :
    count w ∅ L k β test r = count w ∅ L k β test R := by
  have change_bound (r R : ℤ) (le : w β ≤ R) :
      sectionSet w ∅ L k β test r ⊆ sectionSet w ∅ L k β test R := by
    rintro ⟨a,b⟩ ⟨sub,inside,num,ok,eq⟩
    change β+a.sum = b.sum at eq
    change Inside w L r b at inside
    have zero : a = 0 := Multiset.eq_zero_of_forall_notMem fun z hz => notMem_empty z (sub z hz)
    rw [zero,Multiset.sum_zero,add_zero] at eq
    refine ⟨sub,?_,num,ok,by change β+a.sum = b.sum; rwa [zero,Multiset.sum_zero,add_zero]⟩
    intro z hz
    exact ⟨(inside z hz).1,(part_cost inside.above hl hz).trans (eq ▸ le)⟩
  rw [count,count,Set.Subset.antisymm (change_bound r R hi) (change_bound R r lo)]

def Budget (w : G →+ ℤ) (S : Finset G) (β : G) (R : ℤ) : Prop :=
  w β - ∑ z ∈ S, w z ≤ R

theorem Budget.erase (h : Budget w S β R) (hg : g ∈ S) (pos : 0 < w g)
    {j : ℕ} (small : j < k*q) :
    Budget w (S.erase g) (β-k • (q • g)+j • g) R := by
  unfold Budget at *
  rw [← add_sum_erase _ _ hg] at h
  rw [← mul_smul,map_add,map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  have le := mul_le_mul_of_nonneg_right (by omega : (j:ℤ)+1 ≤ ↑(k*q)) pos.le
  rw [add_mul,one_mul] at le
  omega

theorem Budget.cut (h : Budget w S β R) (positive : 0 ≤ w δ) (hl : 1 ≤ L)
    {c : Multiset G} (low : Above w L c) (k : ℕ) :
    Budget w S (β-c.sum-(k-c.card) • δ) R := by
  unfold Budget at *
  have lo := bag_positive w c (fun z hz => lt_of_lt_of_le (by omega : 0 < L) (low z hz))
  have hi := mul_nonneg (show 0 ≤ ((k-c.card:ℕ):ℤ) by omega) positive
  rw [map_sub,map_sub,map_nsmul,nsmul_eq_mul]
  omega

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G : Type} [AddCommGroup G] {w : G →+ ℤ} {S : Finset G}
variable {L D r R : ℤ} {k q : ℕ} {β δ g : G} {test : Multiset G → Prop}

theorem law (finite : Windows w) (hl : 1 ≤ L) (positive : 0 ≤ D) (top : L-1 ≤ R)
    {n : ℕ} (live : 1 ≤ n) (size : S.card+k ≤ n)
    (pos : ∀ z ∈ S, 0 < w z) (per : Periodic w S L D test) (budget : Budget w S β R) :
    Vanish R D n (count w S L k β test) := by
  induction n generalizing S k β test with
  | zero => omega
  | succ n ih =>
    by_cases no : k = 0
    · subst k
      exact constant_vanish positive live fun r _ => fixed_negatives _ _ _ _ _ _ _
    rcases S.eq_empty_or_nonempty with empty|many
    · subst S
      have le : w β ≤ R := by simpa only [Budget,sum_empty,sub_zero] using budget
      exact constant_vanish positive live fun r hr =>
        fixed_positives hl k test (by omega) (le.trans hr)
    obtain ⟨g,hg⟩ := many
    obtain ⟨q,step,ok⟩ := per g hg
    have card := card_erase_add_one hg
    have next : 1 ≤ n := by omega
    have left : Vanish R D n (fun r => ∑ j ∈ range (k*q),
        count w (S.erase g) L k (β-k • (q • g)+j • g) test r) := by
      apply sum_vanish positive
      intro j hj
      apply ih next (by omega) (fun z hz => pos z (mem_erase.mp hz).2)
        (fun z hz => per z (mem_erase.mp hz).2)
      exact budget.erase hg (pos g hg) (mem_range.mp hj)
    have right : Vanish R D n (fun r => ∑ c ∈ (windows finite L D k).erase 0,
        cutCount w S L k β test (q • g) c r) := by
      apply sum_vanish positive
      intro c hc
      obtain ⟨ne,mem⟩ := mem_erase.mp hc
      obtain ⟨low,le⟩ := (mem_windows finite hl).mp mem
      have lt := Multiset.card_pos.mpr ne
      unfold cutCount
      exact ih next (by omega) pos (per.fix low.above)
        (budget.cut (step.symm ▸ positive) hl low.above k)
    rw [Vanish]
    exact (left.add right).congr positive fun r hr =>
      (recurrence finite pos hl hg step positive (top.trans hr) ok k β).symm

theorem bound_law (finite : Windows w) (hl : 1 ≤ L) (positive : 0 ≤ D) (top : L-1 ≤ R)
    {n : ℕ} (a : S.Nonempty) (b : 0 < k) (area : S.card*k ≤ n)
    (pos : ∀ z ∈ S, 0 < w z) (per : Periodic w S L D test) (budget : Budget w S β R) :
    Vanish R D (n+1) (count w S L k β test) := by
  have ha := card_pos.mpr a
  have prod := Nat.mul_le_mul (by omega : 1 ≤ S.card) (by omega : 1 ≤ k)
  have size : S.card + k ≤ n+1 := by nlinarith
  exact law finite hl positive top (by omega) size pos per budget

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Census

noncomputable section

variable {G : Type} [AddCommGroup G] {w : G →+ ℤ} {S : Finset G}
variable {L D r R : ℤ} {k q : ℕ} {β δ g : G} {test : Multiset G → Prop}

def expansion (D : ℤ) (f : ℤ → ℤ) (r : ℤ) (n k : ℕ) :=
  ∑ i ∈ range n, (k.choose i:ℤ) * ((diff D)^[i] f) r

theorem expansion_start (D : ℤ) (f : ℤ → ℤ) (r : ℤ) (n : ℕ) :
    expansion D f r (n+1) 0 = f r := by
  unfold expansion
  rw [sum_range_succ']
  simp only [Nat.choose_eq_zero_of_lt (Nat.succ_pos _),Nat.cast_zero,zero_mul,sum_const_zero,
    Nat.choose_zero_right,Nat.cast_one,one_mul,zero_add,Function.iterate_zero_apply]

theorem expansion_step (D : ℤ) (f : ℤ → ℤ) (r : ℤ) (n k : ℕ) :
    expansion D f r (n+1) (k+1) =
      expansion D (diff D f) r n k + expansion D f r (n+1) k := by
  unfold expansion
  rw [sum_range_succ',sum_range_succ' _ n]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [← add_assoc,← sum_add_distrib]
  apply congrArg (· + f r)
  apply sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,Function.iterate_succ_apply]

theorem Vanish.newton {f : ℤ → ℤ} {n : ℕ} (h : Vanish R D n f) (pos : 0 ≤ D)
    (start : R ≤ r) (t : ℕ) :
    f (r+t*D) = expansion D f r n t := by
  induction n generalizing f t with
  | zero =>
    rw [Vanish] at h
    rw [h _ (by have := mul_nonneg (Int.natCast_nonneg t) pos; omega)]
    simp [expansion]
  | succ n ih =>
    rw [Vanish] at h
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul,add_zero,expansion_start]
    | succ t prev =>
      rw [expansion_step,← ih h t,← prev,diff,Nat.cast_succ,add_mul,one_mul,
        ← add_assoc,sub_add_cancel]

theorem count_newton (finite : Windows w) (hl : 1 ≤ L) (positive : 0 ≤ D) (top : L-1 ≤ R)
    {n : ℕ} (live : 1 ≤ n) (size : S.card+k ≤ n)
    (pos : ∀ z ∈ S, 0 < w z) (per : Periodic w S L D test) (budget : Budget w S β R)
    (start : R ≤ r) (t : ℕ) :
    count w S L k β test (r+t*D) = expansion D (count w S L k β test) r n t :=
  (law finite hl positive top live size pos per budget).newton positive start t

end

end QuotaMoves.Census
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
