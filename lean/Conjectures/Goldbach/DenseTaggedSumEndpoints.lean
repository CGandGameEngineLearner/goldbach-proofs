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
import Conjectures.Goldbach.DenseTaggedSumEndpoints.PartD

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

theorem Conjectures.Goldbach.DenseTaggedSumEndpoints :
  (by
  classical
  exact ∀ (ι H : Type) [AddCommGroup H] [Fintype H] (p : ℕ) (s : Finset ι) (f : ι → ℤ × H),
    0 < p → (∀ i ∈ s, 0 < (f i).1 ∧ (f i).1 ≤ p) →
    6*(Fintype.card H:ℤ)*(p:ℤ)^2 < ∑ i ∈ s, (f i).1 →
    ∃ g : ℤ × H, (∃ i ∈ s, f i = g) ∧
      let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples g)
      let below := fun y : ℤ × H =>
        ∃ u ⊆ s, π (∑ i ∈ u, f i) = π y ∧ (∑ i ∈ u, f i).1 ≤ y.1
      ∀ y, (∃ u ⊆ s, (∑ i ∈ u, f i) = y) ↔ below y ∧ below ((∑ i ∈ s, f i) - y)) := by
  classical
  intro ι H _ _ p s f hp ok high
  let h := Fintype.card H
  let D := fun n : ℕ => n*h
  let A := QuotaMoves.Fiber.cost p h D
  have mono : Monotone D := fun _ _ le => Nat.mul_le_mul_right h le
  have hn : 0 ≤ (h:ℤ) := Int.natCast_nonneg _
  have pn : 0 ≤ (p:ℤ) := Int.natCast_nonneg _
  have estimate (n : ℕ) : QuotaMoves.Tail.budget A n ≤
      2*(p:ℤ)*n*h+4*(n:ℤ)^2*h := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [QuotaMoves.Tail.budget]
      | succ m =>
        let k := m+1
        let t := k/2
        have half : 2*(t:ℤ) ≤ k := by dsimp [t,k]; omega
        have kn : 0 ≤ (k:ℤ) := Int.natCast_nonneg _
        have tn : 0 ≤ (t:ℤ) := Int.natCast_nonneg _
        have ih' := ih t (by dsimp [t,k]; omega)
        have b : QuotaMoves.Fiber.loss ((k:ℤ)*h) (D k) ≤ 3*(k:ℤ)*h := by
          have sub : (((D k-1:ℕ):ℤ)) ≤ ((D k:ℕ):ℤ) := by omega
          rw [show (D k:ℤ) = (k:ℤ)*h by simp only [D,Nat.cast_mul]] at sub
          unfold QuotaMoves.Fiber.loss
          linarith
        have a := mul_le_mul_of_nonneg_left b kn
        have l := mul_le_mul_of_nonneg_left half (mul_nonneg pn hn)
        have q := mul_le_mul_of_nonneg_right
          (mul_le_mul half half (by omega) kn) hn
        rw [QuotaMoves.Tail.budget]
        change A k + QuotaMoves.Tail.budget A t ≤ 2*(p:ℤ)*k*h+4*(k:ℤ)^2*h
        unfold A QuotaMoves.Fiber.cost at ih' ⊢
        rw [show (D k:ℤ) = (k:ℤ)*h by simp only [D,Nat.cast_mul]]
        linarith only [a,l,q,ih']
  have large : QuotaMoves.Tail.budget A p < ∑ i ∈ s, (f i).1 :=
    (estimate p).trans_lt (by dsimp only [h]; linarith only [high])
  obtain ⟨g,mem,_,_,yes⟩ := QuotaMoves.Fiber.product hp mono
    (QuotaMoves.Tail.linear (QuotaMoves.cardinal_cap H)) ok large
  exact ⟨g,mem,fun y => yes.iff y⟩
