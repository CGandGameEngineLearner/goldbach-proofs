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
import Conjectures.Goldbach.SharpAvoidedMultipleWeights.PartC

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

theorem next_power (n : ℕ) (pos : 0 < n) :
    ∃ x : ℤ, n < x ∧ x ≤ 2*(n:ℤ) ∧ ∀ t : ℤ, IsCoprime x (2*t+1) := by
  induction n, pos using Nat.le_induction with
  | base => exact ⟨2,by decide,by decide,fun t => ⟨-t,1,by ring⟩⟩
  | succ n _ ih =>
    obtain ⟨x,lo,hi,cop⟩ := ih
    by_cases h : (↑(n+1:ℕ) : ℤ) < x
    · exact ⟨x,h,by omega,cop⟩
    refine ⟨2*x,by omega,by omega,fun t => ?_⟩
    obtain ⟨a,b,e⟩ := cop t
    exact ⟨-t*a,b+a*x,by linear_combination e⟩

theorem odd_top {m n p d : ℤ} (pos : 0 < n) (nm : n < m) (dp : 0 < d)
    (wide : 2*n ≤ p) : MassRect m n p (m+d) (n*(m+d)+1) := by
  obtain ⟨x,lo,hi,cop⟩ := next_power n.toNat (by omega)
  let y := 2*((m+d-1)/2)+1
  have h : m+d-1 ≤ y ∧ y ≤ m+d := by unfold y; omega
  refine ⟨x,y,by omega,by omega,by omega,h.2,cop _,?_⟩
  have k := mul_le_mul (show n+1 ≤ x by omega) h.1
    (show 0 ≤ m+d-1 by omega) (by omega)
  linarith only [k,nm,dp]

variable {ι κ : Type*} {s t : Finset ι} {u v : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
variable {p d P : ℤ}

theorem Irreducible.protected_strict (e : Irreducible s a u b P)
    (sub : t ⊆ s) (same : ∀ i ∈ t, a i = (u.card : ℤ))
    (vu : v ⊆ u) (room : s.card-t.card < v.card)
    (less : ∀ i ∈ s \ t, ∀ j ∈ v, a i < b j)
    (nm : (u.card : ℤ) < (s.card : ℤ)) (np : (u.card : ℤ) ≤ p) (dp : 0 < d) (few : (s.card : ℤ)-d ≤ t.card)
    (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ (s.card : ℤ)+d)
    (top : ∃ j ∈ u, b j = (s.card : ℤ)+d) : MassRect (s.card : ℤ) (u.card : ℤ) p ((s.card : ℤ)+d) (P+1) := by
  obtain ⟨j,hj,eq⟩ := top
  have h : s.card-t.card ≤ (v.erase j).card := by
    by_cases f : j ∈ v
    · have := card_erase_add_one f; omega
    · rw [erase_eq_of_notMem f]; omega
  have cop := e.protect sub same ((erase_subset _ _).trans vu) h
    (fun i hi k hk => less i hi k (mem_of_mem_erase hk)) hj (notMem_erase _ _)
  rw [eq] at cop
  have bound := sum_le_sum cb
  rw [e.rsum,sum_const,nsmul_eq_mul] at bound
  rcases lt_or_eq_of_le bound with lt|full
  · exact ⟨(u.card : ℤ),(s.card : ℤ)+d,le_rfl,np,by omega,le_rfl,cop,by omega⟩
  rw [full]
  apply odd_top e.flip.left_pos nm dp
  by_contra! small
  have z := sum_two_caps sub (fun i hi => (same i hi).le)
    (fun i hi => (ca i (mem_sdiff.mp hi).1).trans (show p ≤ 2*(u.card : ℤ)-1 by omega))
  rw [e.lsum,full] at z
  have lim := mul_le_mul_of_nonneg_left (show (s.card : ℤ)-t.card ≤ d by omega)
    (show 0 ≤ (u.card : ℤ)-1 by have := e.flip.left_pos; omega)
  linarith only [z,lim,dp]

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

theorem Sizes.first (nm : Sizes m n p d E) (np : n < p) (pm : p ≤ m-2) (dp : 0 < d)
    (lo : 0 < E) (hi : E ≤ n*d) {H : ℤ} (enough : 3*n+E ≤ H*(d+3)) :
    d < H ∧ E ≤ d*H ∧ (E < n*d → E < d*H) ∧ 4*E < m*H := by
  obtain ⟨c,_,_,_,_,f,last⟩ := nm.numeric dp np pm
  have h : d < H := lt_of_mul_lt_mul_right (show d*(d+3) < H*(d+3) by omega) (by omega)
  have z := mul_le_mul_of_nonneg_left enough dp.le
  have w : E ≤ d*H := by
    apply le_of_mul_le_mul_right _ (show 0 < d+3 by omega)
    linarith only [z,hi]
  have s (v : E < n*d) : E < d*H := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ d+3 by omega)
    linarith only [z,v]
  refine ⟨h,w,s,?_⟩
  rcases eq_or_lt_of_le c with g|g
  · have v := s (last g)
    rw [← g,mul_assoc]
    omega
  have v := mul_lt_mul_of_pos_right g (show 0 < H by omega)
  linarith only [v,w]

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
variable {v : Finset κ} {x y : ℤ} {i : ι} {j : κ}

structure Narrow (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P p d : ℤ)
    : Prop extends Irreducible s a u b P where
  excess : (s.card:ℤ)*u.card < P
  floor : (u.card:ℤ) < p
  apart : p ≤ (s.card:ℤ)-2
  step : 0 < d
  region : Sizes s.card u.card p d (P-(s.card:ℤ)*u.card)
  leftCap : ∀ i ∈ s, a i ≤ p
  rightCap : ∀ j ∈ u, b j ≤ (s.card:ℤ)+d
  reached : ∃ j ∈ u, b j = (s.card:ℤ)+d
  blocked : ¬ MassRect s.card u.card p ((s.card:ℤ)+d) (P+1)

namespace Narrow

variable (e : Narrow s a u b P p d)
include e

theorem budget : P-(s.card : ℤ)*(u.card : ℤ) ≤ (u.card : ℤ)*d := by
  have z := sum_le_sum e.rightCap
  rw [sum_const,nsmul_eq_mul,e.rsum] at z
  linarith only [z]

theorem first :
    ∃ x, ∃ S ⊆ s, (∀ i ∈ S, a i = x) ∧ (u.card : ℤ) < x ∧ x ≤ p ∧ (s.card : ℤ)-d ≤ S.card ∧
      (P-(s.card : ℤ)*(u.card : ℤ) < (u.card : ℤ)*d → (s.card : ℤ)-d < S.card) := by
  let V := u.filter fun j => (s.card : ℤ)-2 ≤ b j
  have vu : V ⊆ u := filter_subset _ _
  have high : 3*(u.card : ℤ)+(P-(s.card : ℤ)*(u.card : ℤ)) ≤ (V.card:ℤ)*(d+3) := by
    have rem : ∀ j ∈ u \ V, b j ≤ (s.card : ℤ)-3 := by
      intro j hj
      obtain ⟨k,l⟩ := mem_sdiff.mp hj
      have low : ¬ (s.card : ℤ)-2 ≤ b j := fun h => l (mem_filter.mpr ⟨k,h⟩)
      omega
    have z := sum_two_caps vu (fun j hj => e.rightCap j (vu hj)) rem
    rw [e.rsum] at z
    linarith only [z]
  have small : ∀ i ∈ s, ∀ j ∈ V, a i ≤ b j :=
    fun i hi j hj => (e.leftCap i hi).trans (e.apart.trans (mem_filter.mp hj).2)
  have short : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ V, a j-a i < b k := by
    intro i hi j hj k hk
    have := e.left i hi
    have := small j hj k hk
    omega
  obtain ⟨many,limit,tight,room⟩ := e.region.first e.floor e.apart e.step
    (sub_pos.mpr e.excess) e.budget high
  obtain ⟨x,S,sub,same,pos,bound⟩ := e.toIrreducible.many (Subset.refl _) vu short room
  have dp := e.step
  have few : (s.card : ℤ)-d ≤ (S.card:ℤ) := by
    have := le_of_mul_le_mul_right (bound.trans limit) (by omega : 0 < (V.card:ℤ))
    omega
  have less : ∀ i ∈ s \ S, ∀ j ∈ V, a i < b j := by
    intro i hi j hj
    have k := (mem_sdiff.mp hi).1
    have z := small i k j hj
    by_contra! l
    have y := le_antisymm z l
    rcases e.strict {i} (singleton_subset_iff.mpr k) {j} (singleton_subset_iff.mpr (vu hj))
        (by simpa only [sum_singleton] using y) with h|h
    · exact notMem_empty i (h.1 ▸ mem_singleton_self i)
    · have g := congrArg Finset.card h.1
      rw [card_singleton] at g
      have := e.floor
      have := e.apart
      omega
  have cap := e.toIrreducible.absorb sub same vu (by omega) less
  have ne : x ≠ (u.card : ℤ) := fun z => e.blocked (e.toIrreducible.protected_strict sub
    (fun i hi => (same i hi).trans z) vu (by omega) less
    (by have := e.apart; have := e.floor; omega) e.floor.le e.step few
    e.leftCap e.rightCap e.reached)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  refine ⟨x,S,sub,same,by omega,(same _ hi).symm.le.trans (e.leftCap _ (sub hi)),few,?_⟩
  intro h
  have := lt_of_mul_lt_mul_right (bound.trans_lt (tight h)) (by omega : 0 ≤ (V.card:ℤ))
  omega

end Narrow

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {m n p d E R H W x : ℤ}

structure Counts (m n p d E R H : ℤ) : Prop where
  region : Sizes m n p d E
  np : n < p
  top : p ≤ m-2
  dp : 0 < d
  lo : 0 < E
  hi : E ≤ n*d
  left : m-d ≤ R
  more : E < n*d → m-d < R
  count : H ≤ n
  band : (n-H)*min n (m-d) ≤ n*d-E

namespace Counts
variable (c : Counts m n p d E R H)
include c

theorem wide : 5*n ≤ 6*min n (m-d) := by
  obtain ⟨_,h,z,_⟩ := c.region.numeric c.dp c.np c.top
  have := c.dp
  omega

theorem budget : 5*(n-H) ≤ 6*d := by
  have l := mul_le_mul_of_nonneg_left c.wide (sub_nonneg.mpr c.count)
  have pos := c.dp
  have hi := c.hi
  have lo := c.lo
  have np := pos_of_mul_pos_left (lo.trans_le hi) pos.le
  apply le_of_mul_le_mul_right _ np
  linarith only [l,c.band,lo]

theorem room : 4*E < H*R := by
  have z := c.left
  have dp := c.dp
  have np := c.np
  have m0 := c.top
  have lo := c.lo
  have hi := c.hi
  have y := c.budget
  rcases c.region with ⟨big,_⟩|⟨a,b,_,u,q⟩
  · have h : 4*n ≤ 5*H := by omega
    have r : 5*n < 6*R := by omega
    have w := mul_lt_mul_of_pos_right r (show 0 < H by omega)
    have f := mul_le_mul_of_nonneg_right h (show 0 ≤ n by omega)
    have g := mul_le_mul_of_nonneg_left big (show 0 ≤ n by omega)
    linarith only [w,f,g,hi]
  have l := c.band
  rw [min_eq_left (by omega : n ≤ m-d)] at l
  rcases q with q|⟨g,k,f,t⟩
  · have value : E ≤ H*d := by
      have o := mul_le_mul_of_nonneg_left (show d ≤ n by omega) (sub_nonneg.mpr c.count)
      linarith only [o,l]
    have h := pos_of_mul_pos_left (lo.trans_le value) dp.le
    have v := mul_lt_mul_of_pos_left (show 4*d < R by omega) h
    linarith only [v,value]
  · subst m; subst n; subst d
    have r := c.more (by omega)
    have z := mul_le_mul_of_nonneg_left (show 7 ≤ R by omega) (show 0 ≤ H by omega)
    omega

theorem both (wh : W ≤ H) (loss : (H-W)*R ≤ E)
    (mass : R*x ≤ n*(m+d)) (xp : 0 < x) (cap : x ≤ p) : x < 2*W := by
  have l := c.band
  have z := c.left
  have dp := c.dp
  have np := c.np
  have m0 := c.top
  have lo := c.lo
  have a := c.count
  have n0 : 0 < n := pos_of_mul_pos_left (lo.trans_le c.hi) dp.le
  rcases c.region with ⟨big,_⟩|⟨b,k,pu,_⟩
  · have bound : 4*n ≤ 5*W := by
      apply le_of_mul_le_mul_right _ n0
      have i := mul_le_mul_of_nonneg_left c.wide (sub_nonneg.mpr a)
      have j := mul_le_mul_of_nonneg_left (show 5*n ≤ 6*R by omega) (sub_nonneg.mpr wh)
      have f := mul_le_mul_of_nonneg_left big n0.le
      linarith only [i,j,l,loss,f]
    have ub : 5*x ≤ 7*n := by
      apply le_of_mul_le_mul_right _ (show 0 < R by omega)
      have h := mul_le_mul_of_nonneg_left (show 5*(m+d) ≤ 7*R by omega) n0.le
      linarith only [h,mass]
    omega
  · rw [min_eq_left (by omega : n ≤ m-d)] at l
    have w : n-d < W := by
      apply lt_of_mul_lt_mul_right _ n0.le
      by_cases h : W = H
      · subst W; linarith only [l,lo]
      have y := mul_lt_mul_of_pos_left (show n < R by omega) (show 0 < H-W by omega)
      linarith only [l,y,loss]
    omega

end Counts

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
variable {H R W x y : ℤ}

theorem Counts.product (c : Counts m n p d (P-m*n) R H) (wh : W ≤ H)
    (loss : (H-W)*R ≤ P-m*n) (large : m+d-y < min n (m-d))
    (top : y ≤ m+d) (upper : P ≤ n*y+(H-W)*(m+d-y)) (nx : n < x) :
    m ≤ y ∧ P < x*y := by
  have np := c.np
  have pm := c.top
  have dp := c.dp
  have r := c.left
  obtain ⟨_,z,_,f,sq,_⟩ := c.region.numeric dp np pm
  have n0 : 0 < n := by omega
  have e := mul_le_mul_of_nonneg_left (show m+d-y ≤ R by omega) (sub_nonneg.mpr wh)
  have ym : m ≤ y := by
    apply le_of_mul_le_mul_left _ n0
    linarith only [upper,e,loss]
  refine ⟨ym,?_⟩
  let t := m+d-y
  have t0 : 0 ≤ t := by unfold t; omega
  have td : t ≤ d := by unfold t; omega
  have rate : 2*t+n < 2*R := by omega
  have left := mul_le_mul_of_nonneg_right
    (show P-n*y ≤ (H-W)*t by unfold t; omega) (by omega : 0 ≤ R)
  have right := mul_le_mul_of_nonneg_right loss t0
  have bound : (P-n*y)*(R-t) ≤ n*(t*(d-t)) := by
    unfold t at *
    linarith only [left,right]
  have q : 2*(t*(d-t)) ≤ n := by
    linarith only [sq,sq_nonneg (d-2*t)]
  have gap : P-n*y < n := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ R-t by omega)
    apply bound.trans_lt
    exact mul_lt_mul_of_pos_left (by omega) n0
  have g := mul_le_mul_of_nonneg_right (show n+1 ≤ x by omega) (show 0 ≤ y by omega)
  linarith only [g,gap,ym,pm,np]

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
variable {v : Finset κ} {i : ι} {j : κ}

namespace Narrow
variable (e : Narrow s a u b P p d)
include e

theorem cluster (sub : t ⊆ s) (same : ∀ i ∈ t, a i = x)
    (room : (s.card : ℤ)-d ≤ t.card) (more : P-(s.card : ℤ)*(u.card : ℤ) < (u.card : ℤ)*d → (s.card : ℤ)-d < t.card) :
    ∃ V ⊆ u, Counts (s.card : ℤ) (u.card : ℤ) p d (P-(s.card : ℤ)*(u.card : ℤ)) t.card V.card ∧
      (∀ j ∈ V, (s.card : ℤ)+d-b j < min (u.card : ℤ) ((s.card : ℤ)-d)) ∧
      (∀ j ∈ u \ V, min (u.card : ℤ) ((s.card : ℤ)-d) ≤ (s.card : ℤ)+d-b j) ∧ (t.card:ℤ)*x ≤ (u.card : ℤ)*((s.card : ℤ)+d) := by
  let V := u.filter fun j => (s.card : ℤ)+d-b j < min (u.card : ℤ) ((s.card : ℤ)-d)
  have vu : V ⊆ u := filter_subset _ _
  have l : ∀ j ∈ u \ V, min (u.card : ℤ) ((s.card : ℤ)-d) ≤ (s.card : ℤ)+d-b j := by
    intro j hj
    obtain ⟨h,jv⟩ := mem_sdiff.mp hj
    exact le_of_not_gt fun z => jv (mem_filter.mpr ⟨h,z⟩)
  have mass := sum_le_sum_of_subset_of_nonneg (f := a) sub (fun i hi _ => (e.left i hi).le)
  rw [sum_eq_card_nsmul same,nsmul_eq_mul,e.lsum] at mass
  refine ⟨V,vu,⟨e.region,e.floor,e.apart,e.step,sub_pos.mpr e.excess,e.budget,
    room,more,Int.ofNat_le.mpr (card_le_card vu),?_⟩,
    fun _ h => (mem_filter.mp h).2,l,by linarith only [mass,e.budget]⟩
  have z := sum_two_caps vu (fun i hi => e.rightCap i (vu hi))
    (fun j hj => show b j ≤ (s.card : ℤ)+d-min (u.card : ℤ) ((s.card : ℤ)-d) by have := l j hj; omega)
  rw [e.rsum] at z
  linarith only [z]

end Narrow

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {m n p d H : ℤ}

theorem flat_row (pos : 0 < n) (np : n < p) (pm : p < m) (dp : 0 < d)
    (cap : m*p ≤ n*(m+d)) (bad : ¬ MassRect m n p (m+d) (m*p+1)) :
    p-n < d ∧ (5*d-4 ≤ p ∨ d = 3 ∧ 6 ≤ p ∧ p ≤ 10 ∧ 13 ≤ m) := by
  have k : p-n < d := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ m)
    linarith only [cap,mul_lt_mul_of_pos_right (show n < m by omega) dp]
  refine ⟨k,?_⟩
  have step : 0 < d-1 := by omega
  have stop : ¬ MassRect (m+1) n p (m+1+(d-1)) (m*p+1) := by
    rintro ⟨x,y,l,u,h,b,c,t⟩
    exact bad ⟨x,y,l,u,by omega,by omega,c,t⟩
  have pay : m*p+1 ≤ (m+1)*p := by rw [add_mul,one_mul]; omega
  by_cases even : 2 ∣ p.toNat
  · obtain ⟨six,lim⟩ := even_row pos (by omega) step np pay stop even
    by_cases wide : 3 ≤ d-1
    · have := (lim wide).1; omega
    by_cases easy : 5*d-4 ≤ p
    · exact Or.inl easy
    have d3 : d = 3 := by omega
    refine Or.inr ⟨d3,six,by omega,?_⟩
    have gt7 : 7 < m := by
      by_contra! h
      rw [show m = 7 by omega,show p = 6 by omega] at bad
      exact bad ⟨5,9,by omega,by omega,by omega,by omega,⟨2,-1,by decide⟩,by decide⟩
    have miss (q : ℕ) (prime : q.Prime) (l : m < q) (u : (q:ℤ) ≤ m+d) : False := by
      have cop := (prime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : p.toNat < q))).symm
      exact obstruct_row pos np.le le_rfl pay stop q (by omega) (by omega) cop
    have gt10 : 10 < m := by
      by_contra! h
      exact miss 11 (by decide) (by omega) (by omega)
    by_contra! h
    exact miss 13 (by decide) (by omega) (by omega)
  have := (odd_row pos (by omega) step np.le le_rfl pay stop even).1
  omega

theorem flat_room (pos : 0 < n) (np : n < p) (pm : p < m) (dp : 0 < d)
    (cap : m*p ≤ n*(m+d)) (bad : ¬ MassRect m n p (m+d) (m*p+1))
    (band : (n-H)*p ≤ n*(m+d)-m*p) :
    4*(p-n) < H ∧ p < 2*(H-(p-n)) ∧ d < m := by
  obtain ⟨k,gap⟩ := flat_row pos np pm dp cap bad
  have exactBound : (m+d-p)*(p-n) ≤ (H-p+d)*p := by linarith only [band]
  have lower : p-d < H := by
    have e := (mul_pos (show 0 < m+d-p by omega) (show 0 < p-n by omega)).trans_le exactBound
    have := pos_of_mul_pos_left e (show 0 ≤ p by omega)
    omega
  rcases gap with wide|⟨rfl',lo,hi,big⟩
  · omega
  have one : p-n = 1 := by
    by_contra! h
    have f := mul_le_mul (show (13:ℤ) ≤ m by omega) (show 2 ≤ p-n by omega)
      (by decide) (by omega)
    rw [rfl'] at cap
    linarith only [f,cap,show n ≤ 8 by omega]
  by_cases h : p = 6
  · rw [one,rfl',h] at exactBound
    omega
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

variable {ι κ : Type*} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
variable {p d P : ℤ}

namespace Irreducible
variable (e : Irreducible s a u b P)
include e

theorem cap_equal (ca : ∀ i ∈ s, a i ≤ p) (eq : P = (s.card : ℤ)*p) :
    ∀ i ∈ s, a i = p := by
  intro i hi
  by_contra h
  have z := sum_lt_sum ca ⟨i,hi,lt_of_le_of_ne (ca i hi) h⟩
  rw [e.lsum,sum_const,nsmul_eq_mul,eq] at z
  exact lt_irrefl _ z

theorem full_strict (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ (s.card : ℤ)+d)
    (np : (u.card : ℤ) < p) (pm : p < (s.card : ℤ)) (dp : 0 < d) (eq : P = (s.card : ℤ)*p) :
    MassRect (s.card : ℤ) (u.card : ℤ) p ((s.card : ℤ)+d) (P+1) := by
  have flat := e.cap_equal ca eq
  subst P
  by_contra bad
  have cap := sum_le_sum cb
  rw [e.rsum,sum_const,nsmul_eq_mul] at cap
  let V := u.filter fun j => (s.card : ℤ)+d-p < b j
  have vu : V ⊆ u := filter_subset _ _
  have outside : ∀ j ∈ u \ V, b j ≤ (s.card : ℤ)+d-p := by
    intro j hj
    obtain ⟨h,g⟩ := mem_sdiff.mp hj
    exact le_of_not_gt fun z => g (mem_filter.mpr ⟨h,z⟩)
  have bound := sum_two_caps vu (fun j hj => cb _ (vu hj)) outside
  rw [e.rsum] at bound
  have n0 := e.flip.left_pos
  have m0 := e.left_pos
  obtain ⟨slack,high,dm⟩ := flat_room (H := V.card) n0 np pm dp cap bad
    (by linarith only [bound])
  have short : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ s, b j-b i < a k := by
    intro i hi j hj k hk
    have low : (s.card : ℤ)+d-p < b i := (mem_filter.mp hi).2
    have := cb j (vu hj)
    rw [flat _ hk]; omega
  have room : 4*((s.card : ℤ)*p-(u.card : ℤ)*(s.card : ℤ)) < (V.card : ℤ)*(s.card : ℤ) := by
    linarith only [mul_lt_mul_of_pos_right slack m0]
  obtain ⟨y,W,wv,same,pos,loss⟩ := e.flip.many vu (Subset.refl s) short room
  have few : (V.card:ℤ)-W.card ≤ p-(u.card : ℤ) := by
    apply le_of_mul_le_mul_right _ m0
    linarith only [loss]
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have top : y ≤ (s.card : ℤ)+d := (same j hj).symm.le.trans (cb j (vu (wv hj)))
  have large : (s.card : ℤ) < y := by
    by_contra! low
    have rem : ∀ k ∈ u \ (V \ W), b k ≤ (s.card : ℤ) := by
      intro k hk
      obtain ⟨ku,avoid⟩ := mem_sdiff.mp hk
      by_cases kw : k ∈ W
      · exact (same _ kw).le.trans low
      have kV : k ∉ V := fun h => avoid (mem_sdiff.mpr ⟨h,kw⟩)
      have := outside k (mem_sdiff.mpr ⟨ku,kV⟩)
      have : d ≤ p := by
        obtain ⟨_,h⟩ := flat_row n0 np pm dp cap bad
        omega
      omega
    have z := sum_two_caps (sdiff_subset.trans vu)
      (fun k hk => cb k (vu (mem_sdiff.mp hk).1)) rem
    rw [e.rsum,card_sdiff_of_subset wv,Nat.cast_sub (card_le_card wv)] at z
    have small := mul_le_mul_of_nonneg_right few dp.le
    have strict := mul_lt_mul_of_pos_left dm (sub_pos.mpr np)
    linarith only [z,small,strict]
  have cop := e.heavy (Subset.refl _) (wv.trans vu) flat same
    (by omega) (by omega) (by omega) (by omega)
  have z := mul_lt_mul_of_pos_left large (show 0 < p by omega)
  rw [mul_comm p (s.card : ℤ)] at z
  exact bad ⟨p,y,np.le,le_rfl,large.le,top,cop,by omega⟩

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

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}
variable {p r : ℤ}

theorem Narrow.impossible (e : Narrow s a u b P p d) : False := by
  obtain ⟨x,S,sub,same,nx,xp,room,more⟩ := e.first
  obtain ⟨V,vu,c,low,rem,mass⟩ := e.cluster sub same room more
  have short : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ S, b j-b i < a k := by
    intro i hi j hj k hk
    have := low _ hi
    have := e.rightCap _ (vu hj)
    rw [same _ hk]; omega
  have slack : 4*(P-(u.card : ℤ)*(s.card : ℤ)) < (V.card:ℤ)*S.card := by rw [mul_comm (u.card : ℤ)]; exact c.room
  obtain ⟨y,W,wv,eq,pos,eqs⟩ := e.toIrreducible.flip.many vu sub short slack
  rw [mul_comm (u.card : ℤ) (s.card : ℤ)] at eqs
  have wh : (W.card:ℤ) ≤ V.card := Int.ofNat_le.mpr (card_le_card wv)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have high := e.rightCap _ (vu (wv hj))
  have near := low _ (wv hj)
  rw [eq j hj] at high near
  have top : ∀ k ∈ u \ (V \ W), b k ≤ y := by
    intro k hk
    obtain ⟨h,avoid⟩ := mem_sdiff.mp hk
    by_cases f : k ∈ W
    · exact (eq k f).le
    have absent : k ∉ V := fun v => avoid (mem_sdiff.mpr ⟨v,f⟩)
    have := rem k (mem_sdiff.mpr ⟨h,absent⟩)
    omega
  have z := sum_two_caps (sdiff_subset.trans vu)
    (fun j hj => e.rightCap j (vu (mem_sdiff.mp hj).1)) top
  rw [e.rsum,card_sdiff_of_subset wv,Nat.cast_sub (card_le_card wv)] at z
  obtain ⟨my,pay⟩ := c.product wh eqs near high
    (by linarith only [z]) nx
  have n0 := e.toIrreducible.flip.left_pos
  have m0 := e.toIrreducible.left_pos
  have small := c.both wh eqs mass (by omega) xp
  have lim := (e.region.numeric e.step e.floor e.apart).1
  have step := e.step
  have cop := e.toIrreducible.heavy sub (wv.trans vu) same eq
    (by omega) (by omega) (by omega) small
  exact e.blocked ⟨x,y,nx.le,xp,my,high,cop,by omega⟩

namespace Irreducible

variable (e : Irreducible s a u b P)
include e

theorem total_cap (cap : ∀ i ∈ s, a i ≤ p) : P ≤ (s.card : ℤ)*p := by
  have l := sum_le_sum cap
  rwa [e.lsum,sum_const,nsmul_eq_mul] at l

theorem strict_apart (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ r)
    (more : (s.card : ℤ)*(u.card : ℤ) < P) (np : (u.card : ℤ) < p) (sep : p ≤ (s.card : ℤ)-2) (l : P < (s.card : ℤ)*p) :
    MassRect (s.card : ℤ) (u.card : ℤ) p r (P+1) := by
  obtain ⟨j,hj,top⟩ := exists_max_image u b (card_pos.mp (Nat.cast_pos.mp e.flip.left_pos))
  have high := e.flip.total_cap top
  have rm : (s.card : ℤ) < b j := by
    rw [mul_comm (s.card : ℤ)] at more
    exact lt_of_mul_lt_mul_left (more.trans_le high) e.flip.left_pos.le
  let d := b j-(s.card : ℤ)
  have eq : (s.card : ℤ)+d = b j := by unfold d; omega
  have dp : 0 < d := by omega
  by_contra bad
  have stop : ¬ MassRect (s.card : ℤ) (u.card : ℤ) p ((s.card : ℤ)+d) (P+1) := by
    rintro ⟨x,y,k,t,q,v,c,g⟩
    exact bad ⟨x,y,k,t,q,v.trans (eq.le.trans (cb j hj)),c,g⟩
  have region := row_sizes e.flip.left_pos dp np sep l (by rwa [eq]) stop
  have h : Narrow s a u b P p d := ⟨e,more,np,sep,dp,region,ca,
    fun k hk => (top k hk).trans eq.ge,⟨j,hj,eq.symm⟩,stop⟩
  exact h.impossible

theorem both_full_one (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ p)
    (l : P = (s.card : ℤ)*p) (k : P = (u.card : ℤ)*p) : (s.card : ℤ) = 1 ∧ (u.card : ℤ) = 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp e.left_pos)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp e.flip.left_pos)
  have h := (e.cap_equal ca l _ hi).trans (e.flip.cap_equal cb k _ hj).symm
  rcases e.strict {i} (singleton_subset_iff.mpr hi) {j} (singleton_subset_iff.mpr hj)
      (by simpa only [sum_singleton] using h) with z|z
  · exact (notMem_empty i (z.1 ▸ mem_singleton_self i)).elim
  rw [← z.1,← z.2,card_singleton,card_singleton,Nat.cast_one]
  exact ⟨rfl,rfl⟩

theorem ordered_strict (ord : (u.card : ℤ) ≤ (s.card : ℤ)) (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ r)
    (more : (s.card : ℤ)*(u.card : ℤ) < P) :
    MassRect (s.card : ℤ) (u.card : ℤ) p r (P+1) ∨ p = 2 ∧ r = 2 ∧ (s.card : ℤ) = 1 ∧ (u.card : ℤ) = 1 ∧ P = 2 := by
  have l := e.total_cap ca
  have r0 := e.flip.total_cap cb
  have np := e.flip.left_pos
  have mp := e.left_pos
  have pn : (u.card : ℤ) < p := lt_of_mul_lt_mul_left (more.trans_le l) mp.le
  have rm : (s.card : ℤ) < r := by
    rw [mul_comm (s.card : ℤ)] at more
    exact lt_of_mul_lt_mul_left (more.trans_le r0) np.le
  by_cases pm : p < (s.card : ℤ)
  · left
    rcases lt_or_eq_of_le l with slack|full
    · by_cases sep : p ≤ (s.card : ℤ)-2
      · exact e.strict_apart ca cb more pn sep slack
      exact ⟨p,p+1,pn.le,le_rfl,by omega,by omega,⟨-1,1,by ring⟩,by
        rw [show p+1 = (s.card : ℤ) by omega,mul_comm p (s.card : ℤ)]; omega⟩
    have z := e.full_strict ca (d := r-(s.card : ℤ)) (by rwa [add_sub_cancel]) pn pm (by omega) full
    rwa [add_sub_cancel] at z
  rcases lt_trichotomy p r with h|h|h
  · have v := l.trans_lt (mul_lt_mul_of_pos_right (show (s.card : ℤ) < p+1 by omega) (show 0 < p by omega))
    rw [mul_comm (p+1)] at v
    exact Or.inl ⟨p,p+1,pn.le,le_rfl,by omega,by omega,⟨-1,1,by ring⟩,by omega⟩
  · subst r
    by_cases z : P < (p-1)*p
    · exact Or.inl ⟨p-1,p,by omega,by omega,rm.le,le_rfl,⟨-1,1,by ring⟩,by omega⟩
    have eq : (s.card : ℤ) = p-1 := by
      by_contra! ne
      exact z (l.trans_lt (mul_lt_mul_of_pos_right (by omega) (by omega)))
    have full : P = (s.card : ℤ)*p := le_antisymm l (by rw [eq]; omega)
    have other : P = (u.card : ℤ)*p := le_antisymm r0
      ((mul_le_mul_of_nonneg_right ord (by omega)).trans_eq full.symm)
    obtain ⟨a1,b1⟩ := e.both_full_one ca cb full other
    rw [a1,one_mul] at full
    exact Or.inr (by omega)
  · have v := r0.trans_lt (mul_lt_mul_of_pos_right (show (u.card : ℤ) < r+1 by omega) (by omega))
    exact Or.inl ⟨r+1,r,by omega,by omega,rm.le,le_rfl,⟨1,-1,by ring⟩,by omega⟩

theorem strict_mass (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ r) (more : (s.card : ℤ)*(u.card : ℤ) < P) :
    MassRect (s.card : ℤ) (u.card : ℤ) p r (P+1) ∨ p = 2 ∧ r = 2 ∧ (s.card : ℤ) = 1 ∧ (u.card : ℤ) = 1 ∧ P = 2 := by
  rcases le_total (u.card : ℤ) (s.card : ℤ) with ord|ord
  · exact e.ordered_strict ord ca cb more
  rw [mul_comm] at more
  rcases e.flip.ordered_strict ord cb ca more with h|h
  · exact Or.inl h.turn
  exact Or.inr (by omega)

theorem mass_rectangle (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ r) :
    MassRect (s.card : ℤ) (u.card : ℤ) p r P := by
  rcases eq_or_lt_of_le e.product with flat|more
  · obtain ⟨x,y,nx,xp,my,yr,cop⟩ := e.rectangle ca cb
    refine ⟨x,y,nx,xp,my,yr,cop,?_⟩
    rw [← flat,mul_comm (s.card : ℤ)]
    exact mul_le_mul nx my e.left_pos.le (by have := e.flip.left_pos; omega)
  rcases e.strict_mass ca cb more with z|z
  · obtain ⟨x,y,l,k,h,t,c,v⟩ := z
    exact ⟨x,y,l,k,h,t,c,by omega⟩
  exact ⟨1,2,by omega,by omega,by omega,by omega,⟨1,0,by decide⟩,by omega⟩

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

variable {ι κ : Type*} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
variable {v : Finset κ} {x y d : ℤ} {i : ι} {j : κ}
variable {p r : ℤ}

def OnEdge (m n p r : ℤ) :=
  ∀ x y : ℤ, n ≤ x → x ≤ p → m ≤ y → y ≤ r → IsCoprime x y → x = n ∧ y = m

theorem OnEdge.turn {m n : ℤ} (h : OnEdge m n p r) : OnEdge n m r p := by
  intro x y mx xr ny yp c
  exact (h y x ny yp mx xr c.symm).symm

namespace Irreducible
variable (e : Irreducible s a u b P)
include e

theorem flat_left (eq : P = (s.card : ℤ)*(u.card : ℤ)) (hj : j ∈ u)
    (cap : ∀ i ∈ s, a i ≤ b j) : ∀ i ∈ s, a i = (u.card : ℤ) := by
  have h : ∀ i ∈ s, ∀ l ∈ s, ∀ k ∈ ({j} : Finset κ), a l-a i < b k := by
    intro i hi l hl k hk
    rw [mem_singleton.mp hk]
    have := cap l hl
    have := e.left i hi
    omega
  have slack : 4*(P-(s.card : ℤ)*(u.card : ℤ)) < (s.card : ℤ)*({j} : Finset κ).card := by
    rw [eq,card_singleton,Nat.cast_one,mul_one]
    have := e.left_pos
    omega
  obtain ⟨x,T,sub,same,_,lim⟩ := e.many (Subset.refl _) (singleton_subset_iff.mpr hj)
    h slack
  rw [eq,card_singleton,Nat.cast_one,mul_one] at lim
  have full := eq_of_subset_of_card_le sub (by omega)
  subst T
  have z := e.lsum
  rw [sum_eq_card_nsmul same,nsmul_eq_mul,eq] at z
  have nx := mul_left_cancel₀ e.left_pos.ne' z
  exact fun i hi => (same _ hi).trans nx

theorem equality_case (eq : P = (s.card : ℤ)*(u.card : ℤ)) :
    (∀ i ∈ s, a i = (u.card : ℤ)) ∨ (∀ j ∈ u, b j = (s.card : ℤ)) := by
  obtain ⟨i,hi,top⟩ := exists_max_image s a (card_pos.mp (Nat.cast_pos.mp e.left_pos))
  obtain ⟨j,hj,lim⟩ := exists_max_image u b (card_pos.mp (Nat.cast_pos.mp e.flip.left_pos))
  rcases le_total (a i) (b j) with l|l
  · exact Or.inl (e.flat_left eq hj fun k hk => (top _ hk).trans l)
  · exact Or.inr (e.flip.flat_left (by rw [eq,mul_comm]) hi fun k hk => (lim _ hk).trans l)

theorem edge_right (flat : ∀ i ∈ s, a i = (u.card : ℤ)) (np : (u.card : ℤ) ≤ p)
    (cap : ∀ j ∈ u, b j ≤ r) (edge : OnEdge (s.card : ℤ) (u.card : ℤ) p r) : ∀ j ∈ u, b j = (s.card : ℤ) := by
  apply e.flip.fixed
  intro j hj
  by_contra! h
  exact h.ne (edge _ _ le_rfl np h.le (cap _ hj) (e.saturated flat _ hj)).2.symm

theorem rigid (ca : ∀ i ∈ s, a i ≤ p) (cb : ∀ j ∈ u, b j ≤ r)
    (edge : OnEdge (s.card : ℤ) (u.card : ℤ) p r) :
    (∀ i ∈ s, a i = (u.card : ℤ)) ∧ (∀ j ∈ u, b j = (s.card : ℤ)) ∧ IsCoprime (u.card : ℤ) (s.card : ℤ) := by
  obtain ⟨x,y,nx,xp,my,yr,cop,pay⟩ := e.mass_rectangle ca cb
  obtain ⟨rfl,rfl⟩ := edge _ _ nx xp my yr cop
  have eq : P = (s.card : ℤ)*(u.card : ℤ) := le_antisymm (by rwa [mul_comm (s.card : ℤ)]) e.product
  rcases e.equality_case eq with f|g
  · exact ⟨f,e.edge_right f xp cb edge,cop⟩
  · exact ⟨e.flip.edge_right g yr ca edge.turn,g,cop⟩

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

variable {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {p r m n z : ℤ} {C : ℤ → ℤ → Prop}

theorem split_signs (a : Atom f s) (nz : ∀ i ∈ s, f i ≠ 0) :
    Irreducible (up s f) f (down s f) (fun i => -f i) (weight s f) := by
  obtain ⟨lo,_⟩ := a.both nz
  have left : ∀ i ∈ up s f, 0 < f i := fun _ hi => (mem_filter.mp hi).2
  have right : ∀ i ∈ down s f, 0 < -f i := by
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  refine ⟨sum_pos left lo,left,right,rfl,by rw [← up_neg]; exact a.weight_neg,?_⟩
  intro X hx Y hy eq
  have sep : Disjoint X Y := disjoint_left.mpr fun _ ix iy =>
    (mem_filter.mp (hx ix)).2.not_ge (mem_filter.mp (hy iy)).2.le
  have sub : X ∪ Y ⊆ s := union_subset (hx.trans (filter_subset ..)) (hy.trans (filter_subset ..))
  rcases (X ∪ Y).eq_empty_or_nonempty with emp|ne
  · exact Or.inl (union_eq_empty.mp emp)
  have zero : ∑ i ∈ X ∪ Y, f i = 0 := by
    rw [sum_union sep,eq,sum_neg_distrib,neg_add_cancel]
  have full := a.least _ sub ne zero
  have count := card_union_of_disjoint sep
  rw [full] at count
  have u := card_le_card hx
  have v := card_le_card hy
  have z := division nz
  exact Or.inr ⟨eq_of_subset_of_card_le hx (by omega),eq_of_subset_of_card_le hy (by omega)⟩

theorem sign_bounds (a : Atom f s) (nz : ∀ i ∈ s, f i ≠ 0)
    (lim : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p) :
    1 ≤ ((up s f).card : ℤ) ∧ 1 ≤ ((down s f).card : ℤ) ∧
      Rect (up s f).card (down s f).card p r := by
  have e := split_signs a nz
  exact ⟨e.left_pos,e.flip.left_pos,e.rectangle (fun _ hi => (lim _ (mem_filter.mp hi).1).2)
    (fun _ hi => neg_le.mp (lim _ (mem_filter.mp hi).1).1)⟩

def Primitive (p r : ℤ) (C : ℤ → ℤ → Prop) :=
  ∀ m n : ℤ, 1 ≤ m → 1 ≤ n → m ≤ r → n ≤ p → IsCoprime m n → C m n

def OnSigns (p r : ℤ) (C : ℤ → ℤ → Prop) :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → ℤ), Atom f s → (∀ i ∈ s, f i ≠ 0) →
    (∀ i ∈ s, -r ≤ f i ∧ f i ≤ p) → C (up s f).card (down s f).card

theorem OnSigns.primitive (e : OnSigns p r C) : Primitive p r C := by
  intro m n hm hn mr np cop
  have nz : ∀ i ∈ Ico (-n) m, signs n (-m) i ≠ 0 := by
    intro i _; unfold signs; split <;> omega
  have lim : ∀ i ∈ Ico (-n) m, -r ≤ signs n (-m) i ∧ signs n (-m) i ≤ p := by
    intro i _; unfold signs; split <;> omega
  have l := e _ _ _ (two_signs hm hn cop) nz lim
  have pos : up (Ico (-n) m) (signs n (-m)) = (Ico (-n) m).filter fun i => 0 ≤ i := by
    unfold up
    refine filter_congr ?_
    intro i _
    unfold signs; split <;> omega
  have neg : down (Ico (-n) m) (signs n (-m)) = (Ico (-n) m).filter fun i => ¬0 ≤ i := by
    unfold down
    refine filter_congr ?_
    intro i _
    unfold signs; split <;> omega
  rwa [pos,neg,(halves hm hn).1,(halves hm hn).2] at l

theorem monotone_test (dec : ∀ m n x y : ℤ, 1 ≤ m → 1 ≤ n → m ≤ x → n ≤ y → C x y → C m n) :
    OnSigns p r C ↔ Primitive p r C := by
  refine ⟨OnSigns.primitive,?_⟩
  intro h α t a atom nz lim
  obtain ⟨m0,n0,x,y,l,k,t',s',cop⟩ := sign_bounds atom nz lim
  exact dec _ _ y x m0 n0 t' l (h _ _ (m0.trans t') (n0.trans l) s' k cop.symm)

theorem interval_test :
    OnSigns p r (fun m n => m+n ≤ z) ↔ Primitive p r (fun m n => m+n ≤ z) :=
  monotone_test (by intros; omega)

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves QuotaPlane

namespace QuotaPair

noncomputable section

variable {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {p r m n z : ℤ}
variable {C : ℤ → ℤ → ℤ → Prop}

def OnTriples (p r : ℤ) (C : ℤ → ℤ → ℤ → Prop) :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → ℤ), Atom f s → (∀ i ∈ s, f i ≠ 0) →
    (∀ i ∈ s, -r ≤ f i ∧ f i ≤ p) → C (up s f).card (down s f).card (weight s f)

theorem triple_signs (a : Atom f s) (nz : ∀ i ∈ s, f i ≠ 0)
    (lim : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p) :
    1 ≤ ((up s f).card : ℤ) ∧ 1 ≤ ((down s f).card : ℤ) ∧ 0 < weight s f ∧
      MassRect (up s f).card (down s f).card p r (weight s f) := by
  have e := split_signs a nz
  exact ⟨e.left_pos,e.flip.left_pos,e.pos,
    e.mass_rectangle (fun _ hi => (lim _ (mem_filter.mp hi).1).2)
      (fun _ hi => neg_le.mp (lim _ (mem_filter.mp hi).1).1)⟩

theorem OnTriples.primitive (e : OnTriples p r C) :
    Primitive p r (fun m n => C m n (m*n)) := by
  intro m n hm hn mr np cop
  have nz : ∀ i ∈ Ico (-n) m, signs n (-m) i ≠ 0 := by
    intro i _; unfold signs; split <;> omega
  have lim : ∀ i ∈ Ico (-n) m, -r ≤ signs n (-m) i ∧ signs n (-m) i ≤ p := by
    intro i _; unfold signs; split <;> omega
  have l := e _ _ _ (two_signs hm hn cop) nz lim
  have pos : up (Ico (-n) m) (signs n (-m)) = (Ico (-n) m).filter fun i => 0 ≤ i := by
    unfold up
    refine filter_congr ?_
    intro i _
    unfold signs; split <;> omega
  have neg : down (Ico (-n) m) (signs n (-m)) = (Ico (-n) m).filter fun i => ¬0 ≤ i := by
    unfold down
    refine filter_congr ?_
    intro i _
    unfold signs; split <;> omega
  have constant : ∀ i ∈ up (Ico (-n) m) (signs n (-m)), signs n (-m) i = n := by
    rw [pos]
    exact fun _ hi => ite_eq_left (mem_filter.mp hi).2
  rwa [weight,sum_eq_card_nsmul constant,nsmul_eq_mul,pos,neg,(halves hm hn).1,(halves hm hn).2] at l

theorem triple_test (dec : ∀ m n x y P : ℤ, 1 ≤ m → 1 ≤ n → 0 < P →
    m ≤ x → n ≤ y → P ≤ x*y → C x y (x*y) → C m n P) :
    OnTriples p r C ↔ Primitive p r (fun m n => C m n (m*n)) := by
  refine ⟨OnTriples.primitive,?_⟩
  intro h α t a atom nz lim
  obtain ⟨m0,n0,p0,x,y,l,k,t',s',cop,z⟩ := triple_signs atom nz lim
  rw [mul_comm] at z
  exact dec _ _ y x _ m0 n0 p0 t' l z (h _ _ (m0.trans t') (n0.trans l) s' k cop.symm)

def Pure (s : Finset ι) (f : ι → ℤ) :=
  (∀ i ∈ up s f, f i = ((down s f).card:ℤ)) ∧
  (∀ i ∈ down s f, -f i = ((up s f).card:ℤ)) ∧
  IsCoprime ((down s f).card:ℤ) ((up s f).card:ℤ)

theorem edge_pure (a : Atom f s) (nz : ∀ i ∈ s, f i ≠ 0)
    (lim : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p)
    (edge : OnEdge (up s f).card (down s f).card p r) : Pure s f :=
  (split_signs a nz).rigid (fun _ hi => (lim _ (mem_filter.mp hi).1).2)
    (fun _ hi => neg_le.mp (lim _ (mem_filter.mp hi).1).1) edge

theorem longest_pure (a : Atom f s) (nz : ∀ i ∈ s, f i ≠ 0)
    (lim : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p)
    (best : Primitive p r (fun m n => m+n ≤ (s.card:ℤ))) : Pure s f := by
  apply edge_pure a nz lim
  intro x y nx xp my yr cop
  have e := split_signs a nz
  have b := best y x (e.left_pos.trans_le my) (e.flip.left_pos.trans_le nx) yr xp cop.symm
  have := division nz
  omega

end

end QuotaPair
end

section
open QuotaPlane

namespace QuotaPair

noncomputable section

variable {c d X Y m n p r : ℤ}

theorem bounded_bezout (pc : 0 < c) (pd : 0 < d) (cop : IsCoprime c d) :
    ∃ i j : ℤ, 1 ≤ i ∧ i ≤ c ∧ 0 ≤ j ∧ j < d ∧ i*d-j*c = 1 := by
  obtain ⟨a,b,e⟩ := cop
  let q := (b-1)/c
  let i := (b-1) % c+1
  let j := -(a+q*d)
  have k : i+c*q = b := by
    unfold i q
    linarith only [Int.emod_add_mul_ediv (b-1) c]
  have lo : 1 ≤ i := by unfold i; have := Int.emod_nonneg (b-1) pc.ne'; omega
  have hi : i ≤ c := by unfold i; have := Int.emod_lt_of_pos (b-1) pc; omega
  have eq : i*d-j*c = 1 := by
    unfold j
    linear_combination e + d*k
  refine ⟨i,j,lo,hi,?_,?_,eq⟩
  · have u := mul_le_mul_of_nonneg_right lo pd.le
    by_contra! h
    linarith only [eq,u,pd,mul_neg_of_neg_of_pos h pc]
  · apply lt_of_mul_lt_mul_right _ pc.le
    linarith only [eq,mul_le_mul_of_nonneg_right hi pd.le]

theorem split_peak (pc : 0 < c) (pd : 0 < d) (cop : IsCoprime c d)
    (ray : d*X = c*Y) (xc : c < X) (yd : d < Y)
    (bound : Primitive Y X (fun x y => x*y ≤ (X-c)*Y)) : c = 1 ∧ d = 1 := by
  obtain ⟨i,j,lo,hi,j0,jd,eq⟩ := bounded_bezout pc pd cop
  have u : IsCoprime (X-i) (Y-j) := ⟨-d,c,by linear_combination eq - ray⟩
  have v : IsCoprime (X-(c-i)) (Y-(d-j)) := ⟨d,-c,by linear_combination eq + ray⟩
  have a := bound _ _ (by omega) (by omega) (by omega) (by omega) u
  have b := bound _ _ (by omega) (by omega) (by omega) (by omega) v
  have extra : i*j+(c-i)*(d-j) ≤ 0 := by linarith only [a,b,ray]
  have h := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr jd.le)
  have zj : j = 0 := by
    by_contra! f
    have := mul_pos (show 0 < i by omega) (show 0 < j by omega)
    omega
  have zi : i = c := by
    by_contra! f
    have := mul_pos (show 0 < c-i by omega) (show 0 < d-j by omega)
    rw [zj,mul_zero] at extra
    rw [zj] at this
    omega
  rw [zj,zi,zero_mul,sub_zero] at eq
  have lc := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) pc.le
  have ld := mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) pd.le
  rw [one_mul] at ld
  rw [mul_one] at lc
  omega

theorem primitive_direction (px : 0 < X) (py : 0 < Y) :
    ∃ c d : ℤ, 0 < c ∧ 0 < d ∧ IsCoprime c d ∧ d*X = c*Y := by
  obtain ⟨F⟩ := frame_exists (X,Y) (by intro h; have e : X = 0 := congrArg Prod.fst h; omega)
  have x : X = F.d*F.u := F.first
  have y : Y = F.d*F.v := F.last
  have pd : 0 < (F.d : ℤ) := Nat.cast_pos.mpr F.pos
  refine ⟨F.u,F.v,pos_of_mul_pos_right (px.trans_eq x) pd.le,
    pos_of_mul_pos_right (py.trans_eq y) pd.le,⟨F.a,F.b,F.unit⟩,?_⟩
  linear_combination F.v*x - F.u*y

theorem tied_corners (pm : 0 < m) (pn : 0 < n) (mx : m < X) (ny : n < Y)
    (tie : m*Y = X*n) (bound : Primitive Y X (fun x y => x*y ≤ m*Y)) :
    X = Y ∧ m = X-1 ∧ n = Y-1 := by
  have px := pm.trans mx
  have py := pn.trans ny
  obtain ⟨c,d,pc,pd,cop,ray⟩ := primitive_direction px py
  have gaps : d*(X-m) = c*(Y-n) := by
    apply mul_left_cancel₀ py.ne'
    linear_combination (Y-n)*ray - d*tie
  have cu := Int.le_of_dvd (sub_pos.mpr mx) (cop.dvd_of_dvd_mul_left ⟨Y-n,gaps⟩)
  have dv := Int.le_of_dvd (sub_pos.mpr ny) (cop.symm.dvd_of_dvd_mul_left ⟨X-m,gaps.symm⟩)
  have lim : Primitive Y X (fun x y => x*y ≤ (X-c)*Y) :=
    fun x y a b l h t => (bound x y a b l h t).trans
      (mul_le_mul_of_nonneg_right (by omega) py.le)
  obtain ⟨rfl,rfl⟩ := split_peak pc pd cop ray (by omega) (by omega) lim
  rw [one_mul,one_mul] at ray
  rw [one_mul,one_mul] at gaps
  have h := bound (X-1) Y (by omega) (by omega) (by omega) le_rfl
    ⟨-1,1,by omega⟩
  have := le_of_mul_le_mul_right h py
  omega

end

end QuotaPair
end

section
namespace QuotaPair

noncomputable section

variable {m n x y p r : ℤ}

structure ProductWinner (p r m n : ℤ) : Prop where
  left : 1 ≤ m
  right : 1 ≤ n
  mr : m ≤ r
  np : n ≤ p
  cop : IsCoprime m n
  price : Primitive p r (fun u v => u*v ≤ m*n)

namespace ProductWinner

variable (f : ProductWinner p r m n) (g : ProductWinner p r x y)
include f g

theorem ordered (less : m < x) : p = r ∧ x = r ∧ n = p ∧ m = r-1 ∧ y = p-1 := by
  have a := f.price x y g.left g.right g.mr g.np g.cop
  have b := g.price m n f.left f.right f.mr f.np f.cop
  have tie := le_antisymm b a
  have pos : 0 < n := f.right
  have xpos : 0 < x := g.left
  have yn : y < n := by
    by_contra! h
    exact a.not_gt ((mul_lt_mul_of_pos_right less pos).trans_le
      (mul_le_mul_of_nonneg_left h xpos.le))
  have bound : Primitive n x (fun u v => u*v ≤ m*n) :=
    fun u v l h k t c => f.price _ _ l h (k.trans g.mr) (t.trans f.np) c
  obtain ⟨eq,k,t⟩ := tied_corners f.left g.right less yn tie bound
  have xr := g.mr
  have np := f.np
  have r0 : r = x := by
    by_contra! ne
    have h := f.price (x+1) n (by omega) f.right (by omega) np ⟨1,-1,by omega⟩
    exact h.not_gt (mul_lt_mul_of_pos_right (by omega) pos)
  have p0 : p = n := by
    by_contra! ne
    have h := g.price x (n+1) g.left (by omega) xr (by omega) ⟨-1,1,by omega⟩
    exact h.not_gt (mul_lt_mul_of_pos_left (by omega) xpos)
  omega

theorem unique_or_swap : (m = x ∧ n = y) ∨
    (p = r ∧ ((m = r-1 ∧ n = p ∧ x = r ∧ y = p-1) ∨
     (m = r ∧ n = p-1 ∧ x = r-1 ∧ y = p))) := by
  rcases lt_trichotomy m x with h|h|h
  · have := f.ordered g h; omega
  · subst x
    have a := f.price m y g.left g.right g.mr g.np g.cop
    have b := g.price m n f.left f.right f.mr f.np f.cop
    exact Or.inl ⟨rfl,mul_left_cancel₀ (show m ≠ 0 by have := f.left; omega) (le_antisymm b a)⟩
  · have := g.ordered f h; omega

theorem unique (h : p ≠ r) : m = x ∧ n = y :=
  (f.unique_or_swap g).resolve_right fun z => h z.1

end ProductWinner

theorem square_winners (hp : 2 ≤ p) :
    ProductWinner p p (p-1) p ∧ ProductWinner p p p (p-1) := by
  have high : Primitive p p (fun m n => m*n ≤ (p-1)*p) := by
    intro m n lm ln mr np cop
    by_cases h : m < p
    · exact mul_le_mul (by omega) np (by omega) (by omega)
    have hn : n < p := by
      by_contra! k
      obtain ⟨a,b,e⟩ := cop
      have dv : p ∣ 1 := ⟨a+b,by rw [show m=p by omega,show n=p by omega] at e; linarith only [e]⟩
      have := Int.le_of_dvd (by decide : (0:ℤ) < 1) dv
      omega
    rw [mul_comm (p-1)]
    exact mul_le_mul mr (by omega) (by omega) (by omega)
  exact ⟨⟨by omega,by omega,by omega,le_rfl,⟨-1,1,by omega⟩,high⟩,
    ⟨by omega,by omega,le_rfl,by omega,⟨1,-1,by omega⟩,by rwa [mul_comm p (p-1)]⟩⟩

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPair

noncomputable section

variable {ι : Type*} {s : Finset ι} {f : ι → ℤ} {p r m n P A B C : ℤ}

def BestScore (p r A B C m n P : ℤ) :=
  Primitive p r (fun x y => A*x+B*y+C*(x*y) ≤ A*m+B*n+C*P)

theorem BestScore.edge (best : BestScore p r A B C m n P)
    (lm : 0 < m) (ln : 0 < n) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C)
    (strict : 0 < A ∧ 0 < B ∧ C = 0 ∨ 0 < C ∧ P = m*n) :
    OnEdge m n p r := by
  intro x y nx xp my yr cop
  have z := best y x (lm.trans_le my) (ln.trans_le nx) yr xp cop.symm
  have u := mul_le_mul_of_nonneg_left my a
  have v := mul_le_mul_of_nonneg_left nx b
  rcases strict with ⟨ha,hb,rfl⟩|⟨hc,rfl⟩
  · rw [zero_mul,zero_mul] at z
    by_cases h : n = x
    · have := le_of_mul_le_mul_left (show A*y ≤ A*m by omega) ha
      omega
    have := mul_lt_mul_of_pos_left (lt_of_le_of_ne nx h) hb
    omega
  have l := le_of_mul_le_mul_left (show C*(y*x) ≤ C*(m*n) by omega) hc
  have u1 := le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right my (ln.trans_le nx).le).trans l) lm
  have v1 := le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left nx (lm.trans_le my).le).trans l) ln
  omega

theorem BestScore.no_larger (best : BestScore p r A B C m n P)
    (lm : 0 < m) (ln : 0 < n) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 < C) :
    ¬ MassRect m n p r (P+1) := by
  rintro ⟨x,y,nx,xp,my,yr,cop,h⟩
  have z := best y x (lm.trans_le my) (ln.trans_le nx) yr xp cop.symm
  rw [mul_comm x y] at h
  have := mul_lt_mul_of_pos_left (show P < y*x by omega) c
  have u := mul_le_mul_of_nonneg_left my a
  have v := mul_le_mul_of_nonneg_left nx b
  omega

theorem optimum_shape (atom : Atom f s) (nz : ∀ i ∈ s, f i ≠ 0)
    (lim : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p)
    (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) (kind : 0 < C ∨ 0 < A ∧ 0 < B)
    (best : BestScore p r A B C (Finset.card (up s f) : ℤ) (Finset.card (down s f) : ℤ) (weight s f)) :
    Pure s f ∨ p = 2 ∧ r = 2 ∧ (Finset.card (up s f) : ℤ) = 1 ∧ (Finset.card (down s f) : ℤ) = 1 ∧ weight s f = 2 ∧ A = 0 ∧ B = 0 := by
  have e := split_signs atom nz
  have lm := e.left_pos
  have ln := e.flip.left_pos
  by_cases pos : 0 < C
  · rcases eq_or_lt_of_le e.product with h|h
    · exact Or.inl (edge_pure atom nz lim (best.edge lm ln a b c (Or.inr ⟨pos,h.symm⟩)))
    have upper : ∀ i ∈ up s f, f i ≤ p := fun _ hi => (lim _ (mem_filter.mp hi).1).2
    have lower : ∀ i ∈ down s f, -f i ≤ r := fun _ hi => neg_le.mp (lim _ (mem_filter.mp hi).1).1
    obtain ⟨hp,hr,hm,hn,hw⟩ := (e.strict_mass upper lower h).resolve_left
      (best.no_larger lm ln a b pos)
    have v := best 1 2 (by decide) (by decide) (by omega) (by omega) ⟨1,0,by decide⟩
    have u := best 2 1 (by decide) (by decide) (by omega) (by omega) ⟨0,1,by decide⟩
    rw [hm,hn,hw] at u v
    right
    exact ⟨hp,hr,hm,hn,hw,by omega,by omega⟩
  obtain ⟨ha,hb⟩ := kind.resolve_left pos
  exact Or.inl (edge_pure atom nz lim (best.edge lm ln a b c (Or.inl ⟨ha,hb,by omega⟩)))

theorem heaviest (atom : Atom f s) (nz : ∀ i ∈ s, f i ≠ 0)
    (lim : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p)
    (best : Primitive p r (fun x y => x*y ≤ weight s f)) :
    (Pure s f ∧ ProductWinner p r (Finset.card (up s f) : ℤ) (Finset.card (down s f) : ℤ)) ∨
    (p = 2 ∧ r = 2 ∧ (Finset.card (up s f) : ℤ) = 1 ∧ (Finset.card (down s f) : ℤ) = 1 ∧ weight s f = 2) := by
  have h : BestScore p r 0 0 1 (Finset.card (up s f) : ℤ) (Finset.card (down s f) : ℤ) (weight s f) := by
    intro x y l u k v cop
    simpa using best x y l u k v cop
  rcases optimum_shape (A := 0) (B := 0) (C := 1) atom nz lim
    (by decide) (by decide) (by decide) (Or.inl (by decide)) h
    with pure|rare
  · obtain ⟨lo,hi,x,y,nx,xp,my,yr,_⟩ := sign_bounds atom nz lim
    have eq : weight s f = (Finset.card (up s f) : ℤ)*(Finset.card (down s f) : ℤ) := by rw [weight,sum_eq_card_nsmul pure.1,nsmul_eq_mul]
    rw [eq] at best
    exact Or.inl ⟨pure,lo,hi,my.trans yr,nx.trans xp,pure.2.2.symm,best⟩
  exact Or.inr ⟨rare.1,rare.2.1,rare.2.2.1,rare.2.2.2.1,rare.2.2.2.2.1⟩

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPair

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t u : Finset ι} {f : ι → ℤ}
variable {q : ι → H} {W m n x y : ℤ} {d : ℕ}

structure Reward where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  strict : 0 < c ∨ 0 < a ∧ 0 < b

namespace Reward
variable (R : Reward)

def pay (f : ι → ℤ) (i : ι) := if 0 < f i then R.a+R.c*f i else R.b
def value (m n : ℤ) := R.a*m+R.b*n+R.c*(m*n)

theorem nonneg (f : ι → ℤ) (i : ι) : 0 ≤ R.pay f i := by
  unfold pay
  split
  · rename_i pos
    exact add_nonneg R.ha (mul_nonneg R.hc pos.le)
  exact R.hb

theorem total (nz : ∀ i ∈ t, f i ≠ 0) :
    (∑ i ∈ t, R.pay f i) =
      R.a*(up t f).card + R.b*(down t f).card + R.c*weight t f := by
  have split : (∑ i ∈ t, R.pay f i) =
      (∑ i ∈ up t f, (R.a+R.c*f i))+(∑ _i ∈ down t f, R.b) := by
    rw [up,down,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := nz i hi
    unfold pay; split_ifs <;> omega
  rw [split,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum,weight]
  ring

theorem left (mx : m < x) (ny : n ≤ y) (pn : 0 < n) (px : 0 < x) :
    R.value m n < R.value x y := by
  have a := mul_le_mul_of_nonneg_left mx.le R.ha
  have b := mul_le_mul_of_nonneg_left ny R.hb
  have e := (mul_lt_mul_of_pos_right mx pn).trans_le (mul_le_mul_of_nonneg_left ny px.le)
  unfold value
  rcases R.strict with h|h
  · linarith only [a,b,mul_lt_mul_of_pos_left e h]
  linarith only [b,mul_lt_mul_of_pos_left mx h.1,mul_le_mul_of_nonneg_left e.le R.hc]

theorem right (pm : 0 < m) (ny : n < y) : R.value m n < R.value m y := by
  have e := mul_lt_mul_of_pos_left ny pm
  unfold value
  rcases R.strict with h|h
  · linarith only [mul_le_mul_of_nonneg_left ny.le R.hb,mul_lt_mul_of_pos_left e h]
  linarith only [mul_lt_mul_of_pos_left ny h.2,mul_le_mul_of_nonneg_left e.le R.hc]

theorem cross (h : TagBound f q (R.pay f) s d W) (ts : t ⊆ s) (us : u ⊆ s)
    (left : ∀ i ∈ t, f i = n) (right : ∀ j ∈ u, -f j = m)
    (pm : 0 < m) (pn : 0 < n) (mt : m ≤ t.card) (nu : n ≤ u.card) :
    W-R.value m n ≤ (d:ℤ)*W-(∑ i ∈ s, R.pay f i) := by
  obtain ⟨X,xt,xm⟩ := exists_subset_card_eq (show m.toNat ≤ t.card by omega)
  obtain ⟨Y,yu,yn⟩ := exists_subset_card_eq (show n.toNat ≤ u.card by omega)
  have sep : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i hi hj
    have := left _ (xt hi)
    have := right _ (yu hj)
    omega
  have RY : ∀ j ∈ Y, f j = -m := by
    intro j hj
    have := right j (yu hj)
    omega
  have LX : ∀ i ∈ X, f i = n := fun i hi => left i (xt hi)
  have zero : ∑ i ∈ X ∪ Y, f i = 0 := by
    rw [sum_union sep,sum_eq_card_nsmul LX,sum_eq_card_nsmul RY,xm,yn,
      nsmul_eq_mul,nsmul_eq_mul,Int.toNat_of_nonneg pm.le,Int.toNat_of_nonneg pn.le]
    ring
  have pay : (∑ i ∈ X ∪ Y, R.pay f i) = R.value m n := by
    have a : ∀ i ∈ X, R.pay f i = R.a+R.c*n := by
      intro i hi
      rw [Reward.pay,LX _ hi,ite_eq_left pn]
    have b : ∀ i ∈ Y, R.pay f i = R.b := by
      intro i hi
      rw [Reward.pay,RY _ hi,ite_eq_right (by omega)]
    rw [sum_union sep,sum_eq_card_nsmul a,sum_eq_card_nsmul b,xm,yn,
      nsmul_eq_mul,nsmul_eq_mul,Int.toNat_of_nonneg pm.le,Int.toNat_of_nonneg pn.le,value]
    ring
  rw [← pay]
  exact h.loss_of_nonnegative (fun i _ => R.nonneg _ i)
    (union_subset (xt.trans ts) (yu.trans us))
    ((card_pos.mp (show 0 < X.card by omega)).mono subset_union_left) zero

end Reward

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPair

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t u : Finset ι} {f : ι → ℤ}
variable {q : ι → H} {p r W : ℤ} {d : ℕ} {R : Reward}

structure MarkedPeak (R : Reward) (f : ι → ℤ) (q : ι → H) (s : Finset ι)
    (p r W : ℤ) (d : ℕ) : Prop where
  atom : Atom (fun i => (f i,q i)) s
  cap : ∀ (B : Finset (Finset ι)) (h : Finset ι → H), Atom h B → B.card ≤ d
  nz : ∀ i ∈ s, f i ≠ 0
  steps : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p
  best : Primitive p r (fun m n => R.value m n ≤ W)
  pos : 0 < W
  full : (d:ℤ)*W ≤ ∑ i ∈ s, R.pay f i
  normal : ¬ (p = 2 ∧ r = 2 ∧ R.a = 0 ∧ R.b = 0)

namespace MarkedPeak

variable (h : MarkedPeak R f q s p r W d)
include h

theorem bound : TagBound f q (R.pay f) s d W := by
  refine ⟨h.atom,h.cap,h.pos,?_⟩
  intro v sub a
  have nz : ∀ i ∈ v, f i ≠ 0 := fun i hi => h.nz i (sub hi)
  obtain ⟨lo,hi,_,x,y,nx,xp,my,yr,cop,more⟩ := triple_signs a nz (p := p) (r := r)
    fun i hi => h.steps i (sub hi)
  rw [R.total nz]
  rw [mul_comm x y] at more
  have b := h.best y x (lo.trans my) (hi.trans nx) yr xp cop.symm
  unfold Reward.value at b
  linarith only [b,mul_le_mul_of_nonneg_left nx R.hb,mul_le_mul_of_nonneg_left my R.ha,
    mul_le_mul_of_nonneg_left more R.hc]

theorem form (sub : t ⊆ s) (a : Atom f t) :
    Pure t f ∧ R.value (up t f).card (down t f).card = W := by
  have nz : ∀ i ∈ t, f i ≠ 0 := fun i hi => h.nz i (sub hi)
  have pays := h.bound.tight h.full sub a
  rw [R.total nz] at pays
  have b : BestScore p r R.a R.b R.c (up t f).card (down t f).card (weight t f) := by
    intro x y l k u v c
    rw [pays]
    exact h.best x y l k u v c
  rcases optimum_shape a nz (fun i hi => h.steps _ (sub hi))
      R.ha R.hb R.hc R.strict b with z|⟨x,y,_,_,_,eq1,eq2⟩
  · rw [weight,sum_eq_card_nsmul z.1,nsmul_eq_mul] at pays
    exact ⟨z,pays⟩
  exact (h.normal ⟨x,y,eq1,eq2⟩).elim

theorem le_first (ts : t ⊆ s) (at' : Atom f t) (us : u ⊆ s) (au : Atom f u) :
    (up t f).card ≤ (up u f).card := by
  obtain ⟨ft,vt⟩ := h.form ts at'
  obtain ⟨fu,vu⟩ := h.form us au
  have e := split_signs at' fun i hi => h.nz _ (ts hi)
  have g := split_signs au fun i hi => h.nz _ (us hi)
  by_contra! high
  have lt : ((up u f).card:ℤ) < (up t f).card := by omega
  rcases le_total (down u f).card (down t f).card with l|l
  · have a := R.left lt (Int.ofNat_le.mpr l) g.flip.left_pos e.left_pos
    omega
  have cross := R.cross h.bound ((filter_subset _ _).trans ts) ((filter_subset _ _).trans us)
    ft.1 fu.2.1 g.left_pos e.flip.left_pos lt.le (Int.ofNat_le.mpr l)
  have a := R.left lt (le_refl _) e.flip.left_pos e.left_pos
  have := h.full
  omega

theorem coherent (ts : t ⊆ s) (at' : Atom f t) (us : u ⊆ s) (au : Atom f u) :
    (up t f).card = (up u f).card ∧ (down t f).card = (down u f).card := by
  have fst := le_antisymm (h.le_first ts at' us au) (h.le_first us au ts at')
  have pos := (split_signs at' fun i hi => h.nz _ (ts hi)).left_pos
  have f1 := (h.form ts at').2
  have f2 := (h.form us au).2
  rw [← fst] at f2
  refine ⟨fst,?_⟩
  rcases lt_trichotomy (down t f).card (down u f).card with a|a|a
  · have := R.right pos (Int.ofNat_lt.mpr a); omega
  · exact a
  · have := R.right pos (Int.ofNat_lt.mpr a); omega

end MarkedPeak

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
variable {q : ι → H} {p r W m n : ℤ} {d : ℕ} {R : Reward}

structure Copies (f : ι → ℤ) (s : Finset ι) (m n : ℤ) (d : ℕ) : Prop where
  pm : 0 < m
  pn : 0 < n
  cop : IsCoprime m n
  nz : ∀ i ∈ s, f i ≠ 0
  plus : ∀ i ∈ up s f, f i = n
  minus : ∀ i ∈ down s f, -f i = m
  left : ((up s f).card:ℤ) = d*m
  right : ((down s f).card:ℤ) = d*n

theorem packet_count {B : Finset (Finset ι)} (b : Packets f s B)
    (keep : ι → Prop) [DecidablePred keep] (k : ℕ)
    (h : ∀ u ∈ B, (u.filter keep).card = k) :
    ((s.filter keep).card:ℤ) = (B.card:ℤ)*k := by
  have cnt (v : Finset ι) : (∑ i ∈ v, if keep i then (1:ℤ) else 0) = (v.filter keep).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have a := b.sum (fun i => if keep i then (1:ℤ) else 0)
  rw [cnt] at a
  rw [← a,sum_eq_card_nsmul (b := (k:ℤ)) (fun u hu => by rw [cnt,h u hu]),nsmul_eq_mul]

theorem MarkedPeak.copies (h : MarkedPeak R f q s p r W d) :
    ∃ m n : ℤ, Copies f s m n d ∧ m ≤ r ∧ n ≤ p ∧ R.value m n = W := by
  have zero := ((pair_zero s f q).mp h.atom.zero).1
  obtain ⟨B,b⟩ := packets zero
  have pieces := h.bound.pieces h.full b
  obtain ⟨t,ht⟩ := (b.labels h.atom).nonempty
  have ts := b.sub ht
  have a := b.small t ht
  obtain ⟨pure,price⟩ := h.form ts a
  obtain ⟨l,k,x,y,nx,xp,my,yr,_⟩ := sign_bounds a
    (fun i hi => h.nz i (ts hi)) (fun i hi => h.steps i (ts hi))
  refine ⟨(up t f).card,(down t f).card,
    ⟨l,k,pure.2.2.symm,h.nz,?_,?_,?_,?_⟩,my.trans yr,nx.trans xp,price⟩
  · intro i hi
    obtain ⟨is,pos⟩ := mem_filter.mp hi
    obtain ⟨u,us,iu,z⟩ := marked zero is
    have g := (h.form us z).1.1 i (mem_filter.mpr ⟨iu,pos⟩)
    rwa [(h.coherent us z ts a).2] at g
  · intro i hi
    obtain ⟨is,neg⟩ := mem_filter.mp hi
    obtain ⟨u,us,iu,z⟩ := marked zero is
    have g := (h.form us z).1.2.1 i (mem_filter.mpr ⟨iu,neg⟩)
    rwa [(h.coherent us z ts a).1] at g
  · rw [← pieces]
    exact packet_count b (fun i => 0 < f i) _ fun u hu =>
      (h.coherent (b.sub hu) (b.small _ hu) ts a).1
  · rw [← pieces]
    exact packet_count b (fun i => f i < 0) _ fun u hu =>
      (h.coherent (b.sub hu) (b.small _ hu) ts a).2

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
variable {q : ι → H} {m n x y : ℤ} {d : ℕ} {u v : H}

def ExactPeriod (d : ℕ) (w : H) :=
  (d:ℤ) • w = 0 ∧ ∀ k : ℤ, 0 < k → k < d → k • w ≠ 0

theorem constant_period {w : H} (a : Atom q s) (len : s.card = d)
    (same : ∀ i ∈ s, q i = w) : ExactPeriod d w := by
  have z := a.zero
  rw [sum_eq_card_nsmul same,len,← natCast_zsmul] at z
  refine ⟨z,?_⟩
  intro k kp kd zero
  obtain ⟨t,sub,sz⟩ := exists_subset_card_eq (show k.toNat ≤ s.card by omega)
  have sum : ∑ i ∈ t, q i = 0 := by
    rw [sum_eq_card_nsmul (fun i hi => same i (sub hi)),sz,← natCast_zsmul,
      Int.toNat_of_nonneg kp.le,zero]
  have full := a.least t sub (card_pos.mp (by omega)) sum
  subst t; omega

theorem signed_sum (nz : ∀ i ∈ t, f i ≠ 0)
    (a : ∀ i ∈ up t f, q i = u) (b : ∀ i ∈ down t f, q i = v) :
    (∑ i ∈ t, q i) = ((up t f).card:ℤ) • u + ((down t f).card:ℤ) • v := by
  have split : (∑ i ∈ t, q i) = (∑ i ∈ up t f, q i) + ∑ i ∈ down t f, q i := by
    rw [up,down,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := nz i hi
    split_ifs <;> first | omega | simp
  rw [split,sum_eq_card_nsmul a,sum_eq_card_nsmul b,natCast_zsmul,natCast_zsmul]

theorem signed_counts (cop : IsCoprime m n) (z : x*n+y*(-m) = 0) :
    ∃ k : ℤ, x = k*m ∧ y = k*n := by
  obtain ⟨a,b,bez⟩ := cop
  exact ⟨x*a+y*b,by linear_combination -x * bez + b * z,
    by linear_combination -y * bez - a * z⟩

theorem Copies.tagged (h : Copies f s m n d) (hd : 0 < d)
    (left : ∀ i ∈ up s f, q i = u) (right : ∀ i ∈ down s f, q i = v)
    (period : ExactPeriod d (m • u+n • v)) : Atom (fun i => (f i,q i)) s := by
  have value (t : Finset ι) (ts : t ⊆ s) :
      (∑ i ∈ t, f i) = ((up t f).card:ℤ)*n+((down t f).card:ℤ)*(-m) ∧
      (∑ i ∈ t, q i) = ((up t f).card:ℤ) • u+((down t f).card:ℤ) • v := by
    have nz : ∀ i ∈ t, f i ≠ 0 := fun i hi => h.nz i (ts hi)
    have plus : up t f ⊆ up s f := filter_subset_filter _ ts
    have minus : down t f ⊆ down s f := filter_subset_filter _ ts
    have lower : ∀ i ∈ down t f, f i = -m := by
      intro i hi
      have := h.minus i (minus hi)
      omega
    refine ⟨?_,signed_sum nz (fun i hi => left i (plus hi)) (fun i hi => right i (minus hi))⟩
    rw [signed_sum nz (fun i hi => h.plus i (plus hi)) lower,zsmul_eq_mul,zsmul_eq_mul,
      Int.cast_id,Int.cast_id]
  have pm := h.pm
  have pn := h.pn
  have lim := h.left
  have rem := h.right
  have big := mul_pos (show (0:ℤ) < d by omega) pm
  have sz := division h.nz
  refine ⟨card_pos.mp (by omega),?_,?_⟩
  · obtain ⟨a,b⟩ := value s Subset.rfl
    rw [pair_zero,a,b,lim,rem,mul_smul,mul_smul,← smul_add,period.1]
    exact ⟨by ring,rfl⟩
  intro t sub ne eq
  obtain ⟨a,b⟩ := value t sub
  rw [pair_zero,a,b] at eq
  obtain ⟨k,xk,yk⟩ := signed_counts h.cop eq.1
  have st := division (s := t) fun i hi => h.nz i (sub hi)
  have nt := card_pos.mpr ne
  have kp : 0 < k := by
    by_contra! k0
    have l := mul_nonpos_of_nonpos_of_nonneg k0 pm.le
    have r := mul_nonpos_of_nonpos_of_nonneg k0 pn.le
    omega
  have dk : (d:ℤ) ≤ k := by
    by_contra! kd
    have w := eq.2
    rw [xk,yk,mul_smul,mul_smul,← smul_add] at w
    exact period.2 k kp kd w
  have l := mul_le_mul_of_nonneg_right dk pm.le
  have r := mul_le_mul_of_nonneg_right dk pn.le
  exact eq_of_subset_of_card_le sub (by omega)

end

end QuotaPair
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype H]
variable {s t u : Finset ι} {p : ι → G} {q : ι → H}
variable {B : Finset (Finset ι)} {i j : ι}

namespace Packets

variable (b : Packets p s B) (a : Atom (fun i => (p i,q i)) s)
variable (size : Fintype.card H ≤ B.card)
include b a size

theorem swap_tag (ht : t ∈ B) (hu : u ∈ B) (ne : t ≠ u)
    (hi : i ∈ t) (hj : j ∈ u) (same : p i = p j) : q i = q j := by
  have sep := b.separate ht hu ne
  have jt : j ∉ t := fun h => disjoint_left.mp sep h hj
  have jt' : j ∉ t.erase i := fun h => jt (mem_of_mem_erase h)
  have ji : i ≠ j := fun h => jt (h ▸ hi)
  let v := insert j (t.erase i)
  have sub : v ⊆ t ∪ u :=
    insert_subset (mem_union_right _ hj) ((erase_subset _ _).trans subset_union_left)
  have miss : ∃ k ∈ t ∪ u, k ∉ v :=
    ⟨i,mem_union_left _ hi,fun h => (mem_insert.mp h).elim ji (notMem_erase _ _)⟩
  have zero : ∑ k ∈ v, p k = 0 := by
    rw [show v = insert j (t.erase i) from rfl,sum_insert jt',← same,add_comm,
      sum_erase_add _ _ hi,(b.small _ ht).zero]
  have e := b.two_packets a size ht hu ne sub (insert_nonempty j _) miss zero
  unfold v at e
  rw [sum_insert jt',add_comm,← sum_erase_add t q hi] at e
  exact add_left_cancel e

theorem same_tag (hi : i ∈ s) (hj : j ∈ s) (same : p i = p j)
    (every : ∀ u ∈ B, ∃ k ∈ u, p k = p i) : q i = q j := by
  by_cases tiny : B.card ≤ 1
  · by_contra h
    have cap := card_le_univ ({q i,q j} : Finset H)
    rw [card_insert_of_notMem (notMem_singleton.mpr h),card_singleton] at cap
    omega
  rw [← b.cover] at hi hj
  obtain ⟨t,ht,it⟩ := mem_biUnion.mp hi
  obtain ⟨u,hu,ju⟩ := mem_biUnion.mp hj
  by_cases ne : t ≠ u
  · exact b.swap_tag a size ht hu ne it ju same
  have eq : t = u := of_not_not ne
  subst u
  have := card_erase_add_one ht
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase t).card by omega)
  obtain ⟨nt,vb⟩ := mem_erase.mp hv
  obtain ⟨k,hk,pk⟩ := every v vb
  exact (b.swap_tag a size ht vb nt.symm it hk pk.symm).trans
    (b.swap_tag a size vb ht nt hk ju (pk.trans same))

end Packets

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
variable {q : ι → H} {p r W m n : ℤ} {d : ℕ} {R : Reward}

def TagModel (R : Reward) (f : ι → ℤ) (q : ι → H) (s : Finset ι) (W : ℤ) (d : ℕ) :=
  ∃ m n : ℤ, Copies f s m n d ∧ R.value m n = W ∧
    ∃ u v : H, (∀ i ∈ up s f, q i = u) ∧ (∀ i ∈ down s f, q i = v) ∧
      ExactPeriod d (m • u+n • v)

theorem TagModel.realize (model : TagModel R f q s W d) (hd : 0 < d) :
    Atom (fun i => (f i,q i)) s ∧ (∑ i ∈ s, R.pay f i) = (d:ℤ)*W := by
  obtain ⟨m,n,h,w,u,v,left,right,period⟩ := model
  refine ⟨h.tagged hd left right period,?_⟩
  rw [R.total h.nz,weight,sum_eq_card_nsmul h.plus,nsmul_eq_mul,h.left,h.right,← w,Reward.value]
  ring

theorem Copies.counts (h : Copies f s m n d) (sub : t ⊆ s) (a : Atom f t)
    (pure : Pure t f) : ((up t f).card:ℤ) = m ∧ ((down t f).card:ℤ) = n := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := a.both fun i hi => h.nz i (sub hi)
  have p : up t f ⊆ up s f := filter_subset_filter _ sub
  have r : down t f ⊆ down s f := filter_subset_filter _ sub
  exact ⟨(pure.2.1 j hj).symm.trans (h.minus j (r hj)),(pure.1 i hi).symm.trans (h.plus i (p hi))⟩

theorem MarkedPeak.model [Fintype H] (h : MarkedPeak R f q s p r W d)
    (hd : Fintype.card H ≤ d) : TagModel R f q s W d := by
  obtain ⟨m,n,c,_,_,w⟩ := h.copies
  obtain ⟨B,b⟩ := packets ((pair_zero s f q).mp h.atom.zero).1
  have len := h.bound.pieces h.full b
  have size := hd.trans len.ge
  have both (u : Finset ι) (hu : u ∈ B) :=
    (b.small _ hu).both fun i hi => h.nz _ (b.sub hu hi)
  obtain ⟨t,ht⟩ := (b.labels h.atom).nonempty
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both t ht
  have top : ∀ u ∈ B, up u f ⊆ up s f := fun u hu => filter_subset_filter _ (b.sub hu)
  have bot : ∀ u ∈ B, down u f ⊆ down s f := fun u hu => filter_subset_filter _ (b.sub hu)
  have plus : ∀ k ∈ up s f, q k = q i := by
    intro k hk
    apply b.same_tag h.atom size (mem_filter.mp hk).1 (mem_filter.mp (top _ ht hi)).1
      ((c.plus k hk).trans (c.plus _ (top t ht hi)).symm)
    intro u hu
    obtain ⟨l,hl⟩ := (both u hu).1
    exact ⟨l,(mem_filter.mp hl).1,(c.plus _ (top _ hu hl)).trans (c.plus _ hk).symm⟩
  have minus : ∀ k ∈ down s f, q k = q j := by
    intro k hk
    apply b.same_tag h.atom size (mem_filter.mp hk).1 (mem_filter.mp (bot _ ht hj)).1
      (neg_injective ((c.minus k hk).trans (c.minus _ (bot t ht hj)).symm))
    intro u hu
    obtain ⟨l,hl⟩ := (both u hu).2
    exact ⟨l,(mem_filter.mp hl).1,neg_injective ((c.minus _ (bot _ hu hl)).trans (c.minus _ hk).symm)⟩
  refine ⟨m,n,c,w,q i,q j,plus,minus,constant_period (b.labels h.atom) len ?_⟩
  intro u hu
  have a := b.small u hu
  obtain ⟨l,k⟩ := c.counts (b.sub hu) a (h.form (b.sub hu) a).1
  have nz : ∀ i ∈ u, f i ≠ 0 := fun i hi => h.nz _ (b.sub hu hi)
  rw [signed_sum nz (fun i hi => plus i (top u hu hi)) (fun i hi => minus i (bot u hu hi)),l,k]

theorem tagged_optimum_iff [NeZero d] (tag : ι → ZMod d)
    (nz : ∀ i ∈ s, f i ≠ 0) (steps : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ p)
    (best : Primitive p r (fun m n => R.value m n ≤ W)) (pos : 0 < W)
    (normal : ¬ (p = 2 ∧ r = 2 ∧ R.a = 0 ∧ R.b = 0)) :
    (Atom (fun i => (f i,tag i)) s ∧ (∑ i ∈ s, R.pay f i) = (d:ℤ)*W) ↔
    TagModel R f tag s W d := by
  refine ⟨?_,fun model => model.realize (Nat.pos_of_ne_zero (NeZero.ne d))⟩
  rintro ⟨atom,eq⟩
  have cap : ∀ (B : Finset (Finset ι)) (g : Finset ι → ZMod d), Atom g B → B.card ≤ d := by
    intro B g a
    have z := a.finite
    rwa [ZMod.card] at z
  have h : MarkedPeak R f tag s p r W d := ⟨atom,cap,nz,steps,best,pos,eq.ge,normal⟩
  exact h.model (ZMod.card d).le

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
variable {q : ι → H} {d : ℕ}

def Tiny (f : ι → ℤ) (s : Finset ι) :=
  ∀ i ∈ s, (f i = 1 ∨ f i = 2) ∨ f i = -2

theorem signed_parts (nz : ∀ i ∈ s, f i ≠ 0) (q : ι → H) :
    (∑ i ∈ s, q i) = (∑ i ∈ up s f, q i) + ∑ i ∈ down s f, q i := by
  rw [up,down,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := nz i hi
  split_ifs <;> first | omega | simp

theorem mass_two (a : Atom f t) (nz : ∀ i ∈ t, f i ≠ 0)
    (step : ∀ i ∈ t, -2 ≤ f i ∧ f i ≤ 2) : weight t f ≤ 2 := by
  obtain ⟨l,k,_,x,y,nx,xp,my,yr,cop,val⟩ := triple_signs a nz step
  have h := (square_winners (p := 2) (by decide)).1.price y x
    (l.trans my) (k.trans nx) yr xp cop.symm
  rw [mul_comm x y] at val
  omega

namespace Tiny

variable (h : Tiny f s)
include h

theorem sub (ts : t ⊆ s) : Tiny f t := fun i hi => h i (ts hi)

theorem nz : ∀ i ∈ s, f i ≠ 0 := by
  intro i hi
  have := h i hi; omega

theorem balance (zero : ∑ i ∈ s, f i = 0) :
    weight s f = 2*(down s f).card := by
  have neg : ∀ i ∈ down s f, f i = -2 := by
    intro i hi
    obtain ⟨mem,lt⟩ := mem_filter.mp hi
    have := h i mem; omega
  rw [signed_parts h.nz f,sum_eq_card_nsmul neg,nsmul_eq_mul] at zero
  unfold weight; omega

theorem single (a : Atom f s) : weight s f = 2 ∧ (down s f).card = 1 := by
  have w := mass_two a h.nz (by intro i hi; have := h i hi; omega)
  have z := h.balance a.zero
  have n := (split_signs a h.nz).flip.left_pos
  omega

end Tiny

theorem max_two_bound [Fintype H] (a : Atom (fun i => (f i,q i)) s)
    (nz : ∀ i ∈ s, f i ≠ 0) (step : ∀ i ∈ s, -2 ≤ f i ∧ f i ≤ 2) :
    TagBound f q (fun i => if 0 < f i then f i else 0) s (Fintype.card H) 2 := by
  refine ⟨a,fun _ _ r => r.finite,by decide,?_⟩
  intro t ts z
  rw [← sum_filter]
  exact mass_two z (fun i hi => nz i (ts hi)) (fun i hi => step i (ts hi))

theorem max_two_orient [Fintype H] (a : Atom (fun i => (f i,q i)) s)
    (nz : ∀ i ∈ s, f i ≠ 0) (step : ∀ i ∈ s, -2 ≤ f i ∧ f i ≤ 2)
    (full : weight s f = 2*Fintype.card H) : Tiny f s ∨ Tiny (fun i => -f i) s := by
  by_cases h : ∀ i ∈ s, f i ≠ -1
  · left; intro i hi; have := h i hi; have := nz i hi; have := step i hi; omega
  push Not at h
  obtain ⟨i,hi,fi⟩ := h
  right
  intro j hj
  have fj : f j ≠ 1 := by
    intro z
    have ne : i ≠ j := by rintro rfl; omega
    have sub : ({i,j} : Finset ι) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
    have w := (max_two_bound a nz step).loss_of_nonnegative
      (by intro k _; split <;> omega) sub (insert_nonempty i _)
      (by rw [sum_insert (notMem_singleton.mpr ne),sum_singleton,fi,z]; omega)
    rw [sum_insert (notMem_singleton.mpr ne),sum_singleton,fi,z,← sum_filter] at w
    rw [weight,up] at full
    norm_num at w
    omega
  have := nz j hj
  have := step j hj
  dsimp only
  omega

theorem reflected_atom (a : Atom (fun i => (f i,q i)) s) :
    Atom (fun i => (-f i,q i)) s := by
  refine ⟨a.nonempty,?_,?_⟩
  · rw [pair_zero,sum_neg_distrib,neg_eq_zero]
    exact (pair_zero _ _ _).mp a.zero
  intro t ts ne zero
  rw [pair_zero,sum_neg_distrib,neg_eq_zero] at zero
  exact a.least t ts ne ((pair_zero _ _ _).mpr zero)

theorem reflected_weight (z : ∑ i ∈ s, f i = 0) (nz : ∀ i ∈ s, f i ≠ 0) :
    weight s (fun i => -f i) = weight s f := by
  rw [signed_parts nz f] at z
  rw [weight,up_neg,sum_neg_distrib,weight]
  omega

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
variable {q : ι → H} {d : ℕ} {u v : H}

structure Bundles (f : ι → ℤ) (q : ι → H) (s : Finset ι) (d : ℕ) : Prop where
  small : Tiny f s
  zero : ∑ i ∈ s, f i = 0
  count : (down s f).card = d
  labels : ∃ u v : H, (∀ t ⊆ up s f, (∑ i ∈ t, f i) = 2 → (∑ i ∈ t, q i) = u) ∧
    (∀ i ∈ down s f, q i = v) ∧ ExactPeriod d (u+v)

theorem Tiny.tag_sum (h : Tiny f s)
    (upper : ∀ t ⊆ up s f, (∑ i ∈ t, f i) = 2 → (∑ i ∈ t, q i) = u)
    (lower : ∀ i ∈ down s f, q i = v)
    (sub : t ⊆ s) (zero : ∑ i ∈ t, f i = 0) :
    (∑ i ∈ t, q i) = ((down t f).card:ℤ) • (u+v) := by
  obtain ⟨B,b⟩ := packets zero
  have block (a : Finset ι) (ha : a ∈ B) :=
    (h.sub ((b.sub ha).trans sub)).single (b.small a ha)
  have size := packet_count b (fun i => f i < 0) 1 fun a ha => (block a ha).2
  have k : ((down t f).card:ℤ) = B.card := by simpa only [down,Nat.cast_one,mul_one] using size
  have same : ∀ a ∈ B, ∑ i ∈ a, q i = u+v := by
    intro a ha
    have as' := (b.sub ha).trans sub
    have neg : down a f ⊆ down s f := filter_subset_filter _ as'
    have pos : up a f ⊆ up s f := filter_subset_filter _ as'
    obtain ⟨mass,one⟩ := block a ha
    rw [signed_parts (h.sub as').nz q,upper _ pos mass,
      sum_eq_card_nsmul (fun i hi => lower i (neg hi)),one,one_nsmul]
  rw [← b.sum q,sum_eq_card_nsmul same,k,natCast_zsmul]

theorem negative_mem (nz : ∀ i ∈ s, f i ≠ 0) (ne : s.Nonempty)
    (z : ∑ i ∈ s, f i = 0) : (down s f).Nonempty := by
  by_contra! h
  have pos : ∀ i ∈ s, 0 < f i := by
    intro i hi
    have k : ¬ f i < 0 := by
      intro lt
      have w : i ∈ down s f := mem_filter.mpr ⟨hi,lt⟩
      rw [h] at w
      exact notMem_empty _ w
    have := nz i hi; omega
  exact (sum_pos pos ne).ne' z

theorem Bundles.realize (h : Bundles f q s d) (hd : 0 < d) :
    Atom (fun i => (f i,q i)) s ∧ weight s f = 2*d := by
  obtain ⟨u,v,upper,lower,period⟩ := h.labels
  have cnt := h.count
  have bound : down s f ⊆ s := filter_subset _ _
  have has := (card_pos.mp (show 0 < (down s f).card by omega)).mono bound
  refine ⟨⟨has,?_,?_⟩,by rw [h.small.balance h.zero,cnt]⟩
  · exact (pair_zero s f q).mpr ⟨h.zero,by
      rw [h.small.tag_sum upper lower (Subset.refl _) h.zero,cnt,period.1]⟩
  intro t ts nt z
  obtain ⟨zero,tag⟩ := (pair_zero t f q).mp z
  rw [h.small.tag_sum upper lower ts zero] at tag
  have pos := card_pos.mpr (negative_mem (h.small.sub ts).nz nt zero)
  have all : down t f = down s f := by
    apply eq_of_subset_of_card_le (show down t f ⊆ down s f from filter_subset_filter _ ts)
    by_contra! less
    exact period.2 _ (by omega) (by omega) tag
  by_contra ne
  have rem := sdiff_nonempty.mpr (show ¬ s ⊆ t from fun st => ne (Subset.antisymm ts st))
  obtain ⟨i,hi⟩ := negative_mem (h.small.sub sdiff_subset).nz rem (remove_zero ts h.zero zero)
  obtain ⟨mem,lt⟩ := mem_filter.mp hi
  obtain ⟨is',it⟩ := mem_sdiff.mp mem
  have ii : i ∈ down t f := all.symm ▸ (show i ∈ down s f from mem_filter.mpr ⟨is',lt⟩)
  exact it (mem_filter.mp ii).1

end

end QuotaPair
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

open PacketSum

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {s t : Finset ι} {f : ι → ℤ} {q : ι → G} {m n : ℤ} {d : ℕ} {u v : G}

theorem anchor_free (nz : ∀ i ∈ s, f i ≠ 0) (pn : 0 < n)
    (cop : IsCoprime m n) (period : ExactPeriod d (m • u+n • v))
    (left : ∀ i ∈ up s f, f i = n ∧ q i = u)
    (right : ∀ i ∈ down s f, f i = -m ∧ q i = v)
    (few : ((down s f).card:ℤ) < d*n) : Avoids (fun i => (f i,q i)) s := by
  intro t sub live zero
  have pos : up t f ⊆ up s f := filter_subset_filter _ sub
  have neg : down t f ⊆ down s f := filter_subset_filter _ sub
  have small : ∀ i ∈ t, f i ≠ 0 := fun i hi => nz i (sub hi)
  obtain ⟨z,w⟩ := (pair_zero _ _ _).mp zero
  have more := card_pos.mpr (negative_mem small live z)
  rw [signed_sum small (fun i hi => (left i (pos hi)).1)
    (fun i hi => (right i (neg hi)).1),zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id] at z
  obtain ⟨k,l,r⟩ := signed_counts cop z
  rw [signed_sum small (fun i hi => (left i (pos hi)).2)
    (fun i hi => (right i (neg hi)).2),l,r,mul_smul,mul_smul,← smul_add] at w
  apply period.2 k _ _ w
  · by_contra! no
    have := mul_nonpos_of_nonpos_of_nonneg no pn.le
    omega
  apply (mul_lt_mul_iff_left₀ pn).mp
  have := card_le_card neg
  omega

theorem anchor_join {M : Type*} [AddCommGroup M] {g : ι → M}
    (main : M →+ G) (aux : M →+ H) (sub : t ⊆ s)
    (core : Avoids (fun i => main (g i)) (s \ t))
    (suffix : Atom (fun i => aux (g i)) t) (off : ∀ i ∈ s, i ∉ t → aux (g i) = 0)
    (zero : ∑ i ∈ s, g i = 0) : Atom g s := by
  have a := core.append sub suffix off (by rw [← map_sum,zero,map_zero])
  refine ⟨a.nonempty,zero,?_⟩
  intro v vs nz z
  apply a.least v vs nz
  rw [pair_zero,← map_sum,← map_sum,z,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

end

end QuotaPair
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
variable {A B : Finset ι} {c : ℤ}

theorem inverse (atom : Atom f (A ∪ B)) (a : Axis w g π) (h : Span f A g c)
    (dis : Disjoint A B) (live : B.Nonempty) (neg : ∀ i ∈ B, w (f i) < 0) :
    Atom (fun i => π (f i)) B := by
  have eq : (A ∪ B) \ A = B := by
    ext i
    have out : i ∈ B → i ∉ A := fun hi => disjoint_right.mp dis hi
    simp only [mem_sdiff,mem_union]
    grind
  have q : Layout ((A ∪ B) \ A) B (fun i => {i}) := by
    rw [eq]
    refine ⟨by ext; simp,?_,by simp⟩
    intro i _ j _ ne
    exact disjoint_singleton_left.mpr (by simpa using ne)
  have sum := atom.zero
  rw [sum_union dis,h.total] at sum
  have total := eq_neg_of_add_eq_zero_right sum
  refine ⟨live,?_,?_⟩
  · rw [← map_sum,total,map_neg,map_zsmul,a.vanish,smul_zero,neg_zero]
  intro u sub ne z
  refine cut atom a subset_union_left h Subset.rfl q (k := 1) ?_ (by decide) ?_ sub ne ?_
  · intro i hi
    rw [sum_singleton]
    exact Int.le_sub_one_of_lt (neg i hi)
  · rw [eq,← map_sum,total,map_neg,map_zsmul,zsmul_eq_mul,Int.cast_id]
    omega
  simpa only [sum_singleton] using z

theorem lift_atom (w : G →+ ℤ) (π : G →+ Q)
    (pos : ∀ i ∈ A, 0 < w (f i)) (off : ∀ i ∈ A, π (f i) = 0)
    (z : ∑ i ∈ A ∪ B, f i = 0) (neg : Atom (fun i => π (f i)) B) :
    Atom f (A ∪ B) := by
  have inside (i : ι) (h : i ∈ A ∪ B) (no : i ∉ B) : i ∈ A :=
    (mem_union.mp h).resolve_right no
  apply QuotaPair.anchor_join w π subset_union_right _ neg (fun i hi no => off _ (inside i hi no)) z
  intro u sub ne
  exact (sum_pos (fun i hi => pos _ (inside i (mem_sdiff.mp (sub hi)).1 (mem_sdiff.mp
    (sub hi)).2)) ne).ne'

theorem uniform_iff (a : Axis w g π) (same : ∀ i ∈ A, f i = g)
    (z : ∑ i ∈ A ∪ B, f i = 0) (dis : Disjoint A B) (live : B.Nonempty)
    (neg : ∀ i ∈ B, w (f i) < 0) :
    Atom f (A ∪ B) ↔ Atom (fun i => π (f i)) B := by
  refine ⟨fun h => inverse h a (Span.uniform same) dis live neg,?_⟩
  exact lift_atom w π (fun i hi => by rw [same i hi]; exact a.pos)
    (fun i hi => by rw [same i hi]; exact a.vanish) z

theorem copies (a : Axis w g π) (live : B.Nonempty) (neg : ∀ i ∈ B, w (f i) < 0)
    (z : ∑ i ∈ B, π (f i) = 0) :
    ∃ n : ℕ, 0 < n ∧ n • g + ∑ i ∈ B, f i = 0 := by
  rw [← map_sum] at z
  obtain ⟨k,e⟩ := (a.kernel _).mp z
  have lt := sum_neg neg live
  rw [← map_sum,e,map_zsmul,zsmul_eq_mul,Int.cast_id] at lt
  have sign : k < 0 := (mul_lt_mul_iff_left₀ a.pos).mp (by rwa [zero_mul])
  refine ⟨(-k).toNat,by omega,?_⟩
  rw [e,← natCast_zsmul g,Int.toNat_of_nonneg (by omega),neg_smul,neg_add_cancel]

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

variable {ι G Q R : Type} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup R]
variable {w : G →+ ℤ} {f : ι → G} {π : G →+ Q} {τ : G →+ R} {g : G}
variable {B : Finset ι} {p k : ℤ} {d : ℕ}

def UniformCap (w : G →+ ℤ) (p : ℤ) (d : ℕ) : Prop :=
  ∀ y : G, 0 < w y → w y ≤ p →
    ∃ (H : Type) (_ : AddCommGroup H) (φ : G →+ H), Axis w y φ ∧ Cap H d

theorem longer (a : Axis w g π) (b : Axis w (k • g) τ)
    (hk : 2 ≤ k) (neg : Atom (fun i => π (f i)) B) (cap : Cap R d) : B.card < d := by
  obtain ⟨v,hv⟩ := neg.nonempty
  let x : ι → G := fun i => if i = v then g else f i
  have at_v : x v = g := by simp [x]
  have no (t : Finset ι) (sub : t ⊆ B) (out : v ∉ t)
      (z : (∑ i ∈ t, π (x i)) = 0) : t = ∅ := by
    by_contra bad
    have eq (i : ι) (hi : i ∈ t) : x i = f i := by
      simp [x,show i ≠ v from fun e => out (e ▸ hi)]
    have all := neg.least _ sub (nonempty_iff_ne_empty.mpr bad)
      (by rw [← z]; exact sum_congr rfl (fun i hi => congrArg π (eq i hi).symm))
    exact out (all.symm ▸ hv)
  apply short cap (q := fun i => τ (x i))
  intro t sub live z
  rw [← map_sum] at z
  obtain ⟨j,eq⟩ := (b.kernel _).mp z
  have proj : (∑ i ∈ t, π (x i)) = 0 := by
    rw [← map_sum,eq,map_zsmul,map_zsmul,a.vanish,smul_zero,smul_zero]
  have hit : v ∈ t := by
    by_contra miss
    exact live.ne_empty (no t sub miss proj)
  rw [← sum_erase_add _ _ hit,at_v,a.vanish,add_zero] at proj
  have empty := no (t.erase v) ((erase_subset _ _).trans sub) (notMem_erase _ _) proj
  rw [← sum_erase_add _ _ hit,empty,sum_empty,zero_add,at_v,smul_smul] at eq
  have test := congrArg w eq
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id] at test
  have one : 1 = j*k := mul_right_cancel₀ a.pos.ne' (by rwa [one_mul])
  rcases le_or_gt j 0 with h|h
  · have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ k by omega)
    omega
  have := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (show 0 ≤ k by omega)
  omega

theorem no_double (a : Axis w g π) (all : UniformCap w p d)
    (neg : Atom (fun i => π (f i)) B) (many : d ≤ B.card) : p < 2*w g := by
  by_contra! bad
  have pos := a.pos
  have e : w ((2:ℤ) • g) = 2*w g := by rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
  obtain ⟨H,inst,τ,b,cap⟩ := all ((2:ℤ) • g) (by omega) (by omega)
  exact many.not_gt (longer a b le_rfl neg cap)

theorem Axis.only (a : Axis w g π) (more : p < 2*w g) {z : G}
    (pos : 0 < w z) (top : w z ≤ p) (zero : π z = 0) : z = g := by
  obtain ⟨j,rfl⟩ := (a.kernel _).mp zero
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id] at pos top
  have lo : 0 < j := (mul_pos_iff_of_pos_right a.pos).mp pos
  have hi := (mul_lt_mul_iff_left₀ a.pos).mp (top.trans_lt more)
  rw [show j = 1 by omega,one_zsmul]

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
variable {A B : Finset ι} {p r P N : ℤ} {d : ℕ}

structure Data (f : ι → G) (w : G →+ ℤ) (A B : Finset ι) (p r P : ℤ) : Prop where
  atom : Atom f (A ∪ B)
  dis : Disjoint A B
  neg_live : B.Nonempty
  hp : 0 < p
  hr : 0 < r
  pos : ∀ i ∈ A, 0 < w (f i) ∧ w (f i) ≤ p
  neg : ∀ i ∈ B, -r ≤ w (f i) ∧ w (f i) < 0
  mass : P = -(∑ i ∈ B, w (f i))

def allocation (p N : ℤ) (d : ℕ) : ℤ := p*max (N+d-2) (3*d-2:ℤ)

theorem Data.positive (e : Data f w A B p r P) : (∑ i ∈ A, w (f i)) = P := by
  have z := congrArg w e.atom.zero
  rw [sum_union e.dis,map_add,map_sum,map_sum,map_zero] at z
  rw [e.mass]
  exact eq_neg_of_add_eq_zero_left z

theorem Data.bound (e : Data f w A B p r P) (h : Ready f A g π) (a : Axis w g π)
    (cap : Cap Q d) (prior : (B.card:ℤ) ≤ N) (big : allocation p N d < P) : B.card ≤ d := by
  have lt := (mul_le_mul_of_nonneg_left (le_max_left (N+d-2) (3*d-2:ℤ)) e.hp.le).trans_lt big
  have step := mul_le_mul_of_nonneg_left prior e.hp.le
  refine h.bound e.atom a cap e.dis e.neg_live e.hp (fun i hi => (e.pos i hi).2)
    (fun i hi => by have := (e.neg i hi).2; omega) ?_
  rw [← e.mass]
  linarith only [step,lt]

theorem Data.saturated (e : Data f w A B p r P) (few : B.card ≤ d)
    (full : ((d:ℤ)-1)*r+p-1 < P) :
    B.card = d ∧ ∀ i ∈ B, w (f i) ≤ -p := by
  have each (t : Finset ι) (sub : t ⊆ B) : -(r*t.card) ≤ ∑ i ∈ t, w (f i) := by
    have bound := sum_le_sum (s := t) (fun i hi => (e.neg i (sub hi)).1)
    rwa [sum_const,nsmul_eq_mul,mul_neg,mul_comm] at bound
  have large : (d:ℤ) ≤ B.card := by
    by_contra! bad
    have too := mul_le_mul_of_nonneg_right (show (B.card:ℤ) ≤ d-1 by omega) e.hr.le
    rw [mul_comm (B.card:ℤ)] at too
    have bound := each B Subset.rfl
    have := e.hp
    rw [e.mass] at full
    omega
  have eq : B.card = d := by omega
  refine ⟨eq,?_⟩
  intro i hi
  have lim := each (B.erase i) (erase_subset _ _)
  have num : ((B.erase i).card:ℤ) = d-1 := by
    have := card_erase_add_one hi
    omega
  rw [num,mul_comm r] at lim
  rw [e.mass,← sum_erase_add _ _ hi] at full
  omega

theorem Data.rigid (e : Data f w A B p r P) (h : Ready f A g π) (a : Axis w g π)
    (cap : Cap Q d) (all : UniformCap w p d) (prior : (B.card:ℤ) ≤ N)
    (big : allocation p N d < P) (full : ((d:ℤ)-1)*r+p-1 < P) :
    B.card = d ∧ p < 2*w g ∧ (∀ i ∈ A, f i = g) ∧ Atom (fun i => π (f i)) B := by
  obtain ⟨num,deep⟩ := e.saturated (e.bound h a cap prior big) full
  have lt := (mul_le_mul_of_nonneg_left (le_max_right (N+d-2) (3*d-2:ℤ)) e.hp.le).trans_lt big
  have zero := h.vanish e.atom a cap e.dis num.ge e.hp (fun i hi => (e.pos i hi).2)
    deep (by rw [num,← e.mass]; linarith only [lt,Nat.cast_nonneg (α := ℤ) d])
  obtain ⟨c,span⟩ := h.entire zero
  have tail := inverse e.atom a span e.dis e.neg_live (fun i hi => (e.neg i hi).2)
  have more := no_double a all tail num.ge
  exact ⟨num,more,fun i hi => a.only more (e.pos i hi).1 (e.pos i hi).2 (zero i hi),tail⟩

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
variable {A U t : Finset ι} {u p q : ℤ} {d : ℕ}

theorem band_weight (inside : t ⊆ A) (pos : ∀ i ∈ A, 0 < w (f i))
    (band : Band w f U u) (hu : 0 < u) (few : ((U \ t).card:ℤ) ≤ 2*q-1) :
    (∑ i ∈ U, w (f i)) ≤ (∑ i ∈ t, w (f i)) + u*(2*q-1) := by
  have one := sum_le_sum_of_subset_of_nonneg (show U ∩ t ⊆ t from inter_subset_right)
    (f := fun i => w (f i)) (fun i hi _ => (pos _ (inside hi)).le)
  have two := sum_le_sum (s := U \ t) (fun i hi => (band i (mem_sdiff.mp hi).1).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at two
  have eq : U \ (U ∩ t) = U \ t := by ext; simp only [mem_sdiff,mem_inter]; grind
  have same := sum_sdiff (f := fun i => w (f i)) (show U ∩ t ⊆ U from inter_subset_left)
  rw [eq] at same
  have rest := two.trans (mul_le_mul_of_nonneg_left few hu.le)
  omega

theorem concentrate [Fintype Q] (a : Axis w g π) (cap : Cap Q d)
    (order : (Fintype.card Q:ℤ) ≤ q) (sub : U ⊆ A) (hp : 0 < p)
    (pos : ∀ i ∈ A, 0 < w (f i) ∧ w (f i) ≤ p) (band : Band w f U u)
    (hu : 0 < u) (freq : Popular f U g)
    (large : p*d+u*(2*q-1) < ∑ i ∈ U, w (f i)) : Ready f A g π := by
  intro E _ one out
  obtain ⟨t,c,h⟩ := longest f (A \ E) a
  refine ⟨t,h.sub,c,h.toSpan,h.free a cap hp (fun i hi => pos _ (mem_sdiff.mp hi).1) ?_⟩
  have small := h.band_rest a sub (fun i hi => (pos _ hi).1) band freq out
  have incl : U \ t ⊆ (U \ E) \ t ∪ E := by
    intro i hi
    by_cases yes : i ∈ E
    · exact mem_union_right _ yes
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,yes⟩,(mem_sdiff.mp hi).2⟩)
  have num := (card_le_card incl).trans (card_union_le _ _)
  have many := band_weight (h.sub.trans sdiff_subset) (fun i hi => (pos _ hi).1)
    band hu (show ((U \ t).card:ℤ) ≤ 2*q-1 by omega)
  rw [h.toSpan.weight w] at many
  rw [mul_comm (d:ℤ),add_mul,one_mul]
  have := a.pos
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

variable {ι G : Type} [AddCommGroup G]
variable {w : G →+ ℤ} {f : ι → G} {A : Finset ι} {n : ℕ}

def budget (C : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => C (k+1) + budget C ((k+1)/2)
termination_by n => n
decreasing_by omega

def charge (p h : ℤ) (D : ℕ → ℕ) (u : ℕ) : ℤ :=
  p*D u + (u:ℤ)*(2*((u:ℤ)*h)-1)

theorem charge_nonneg {p h : ℤ} {D : ℕ → ℕ} (hp : 0 < p) (hh : 0 < h)
    {u : ℕ} (hu : 0 < u) : 0 ≤ charge p h D u := by
  have a : 0 < (u:ℤ) := by omega
  have b := mul_pos a hh
  exact add_nonneg (mul_nonneg hp.le (Nat.cast_nonneg _))
    (mul_nonneg a.le (by omega))

theorem rich (C : ℕ → ℤ) (nonneg : ∀ u, 0 < u → 0 ≤ C u)
    (pos : ∀ i ∈ A, 0 < w (f i) ∧ w (f i) ≤ n)
    (large : budget C n < ∑ i ∈ A, w (f i)) :
    ∃ u : ℕ, 0 < u ∧ u ≤ n ∧ ∃ U ⊆ A, U.Nonempty ∧ Band w f U u ∧
      C u < ∑ i ∈ U, w (f i) := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    cases n with
    | zero =>
      have empty : A = ∅ := by
        by_contra bad
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr bad
        have := pos i hi
        omega
      simp [budget,empty] at large
    | succ k =>
      let l := (k+1)/2
      let U := A.filter (fun i => (l:ℤ) < w (f i))
      have sub : U ⊆ A := filter_subset _ _
      have hl : l < k+1 := by dsimp [l]; omega
      by_cases top : C (k+1) < ∑ i ∈ U, w (f i)
      · refine ⟨k+1,by omega,le_rfl,U,sub,?_,?_,top⟩
        · apply nonempty_iff_ne_empty.mpr
          intro empty
          rw [empty,sum_empty] at top
          exact (nonneg _ (by omega)).not_gt top
        intro i hi
        obtain ⟨_,up⟩ := pos i (sub hi)
        have val := (mem_filter.mp hi).2
        dsimp only [l] at val
        exact ⟨by omega,up⟩
      have bottom (i : ι) (hi : i ∈ A \ U) : 0 < w (f i) ∧ w (f i) ≤ l := by
        obtain ⟨ha,no⟩ := mem_sdiff.mp hi
        exact ⟨(pos i ha).1,le_of_not_gt (fun big => no (mem_filter.mpr ⟨ha,big⟩))⟩
      have rest : budget C l < ∑ i ∈ A \ U, w (f i) := by
        have eq := sum_sdiff (f := fun i => w (f i)) sub
        rw [budget] at large
        change C (k+1) + budget C l < _ at large
        omega
      obtain ⟨u,hu,low,V,vs,live,band,mass⟩ := ih l hl bottom rest
      exact ⟨u,hu,low.trans hl.le,V,vs.trans sdiff_subset,live,band,mass⟩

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
variable {w : G →+ ℤ} {f : ι → G} {A B : Finset ι}
variable {p : ℕ} {h r P N : ℤ} {D : ℕ → ℕ}

structure Catalog (w : G →+ ℤ) (p : ℕ) (h : ℤ) (D : ℕ → ℕ) : Prop where
  order_pos : 0 < h
  bound : ∀ u : ℕ, 0 < u → u ≤ p → D u ≤ D p
  realize : ∀ u : ℕ, 0 < u → u ≤ p → ∀ y : G, 0 < w y → w y ≤ u →
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (π : G →+ Q),
      Axis w y π ∧ (Fintype.card Q:ℤ) ≤ u*h ∧ Cap Q (D u)

def threshold (p : ℕ) (h N : ℤ) (D : ℕ → ℕ) : ℤ :=
  max (budget (charge p h D) p) (allocation p N (D p))

theorem Catalog.uniform (book : Catalog w p h D) (hp : 0 < p) :
    UniformCap w p (D p) := by
  intro g pos up
  obtain ⟨Q,i,_,π,a,_,cap⟩ := book.realize p hp le_rfl g pos up
  exact ⟨Q,i,π,a,cap⟩

theorem Catalog.choose (book : Catalog w p h D)
    (e : Data f w A B p r P) (big : threshold p h N D < P) :
    ∃ (g : G) (Q : Type) (_ : AddCommGroup Q) (π : G →+ Q),
      0 < w g ∧ w g ≤ p ∧ Axis w g π ∧ Cap Q (D p) ∧ Ready f A g π := by
  have high := (le_max_left _ _).trans_lt big
  rw [← e.positive] at high
  obtain ⟨u,hu,up,U,sub,live,band,large⟩ := rich (charge p h D)
    (fun _ hz => charge_nonneg e.hp book.order_pos hz) e.pos high
  obtain ⟨g,freq⟩ := popular f live
  obtain ⟨i,iu,eq⟩ := freq.1
  have pos := (e.pos i (sub iu)).1
  have top := (band i iu).2
  rw [eq] at pos top
  obtain ⟨Q,inst,fin,π,a,order,cap⟩ := book.realize u hu up g pos top
  refine ⟨g,Q,inst,π,pos,by omega,a,fun α s l at' =>
    (cap α s l at').trans (book.bound u hu up),?_⟩
  exact concentrate a cap order sub e.hp e.pos band (by omega) freq large

theorem Catalog.count (book : Catalog w p h D) (e : Data f w A B p r P)
    (prior : (B.card:ℤ) ≤ N) (big : threshold p h N D < P) : B.card ≤ D p := by
  obtain ⟨_,_,_,_,_,_,a,cap,h⟩ := book.choose e big
  exact e.bound h a cap prior ((le_max_right _ _).trans_lt big)

theorem Catalog.peak (book : Catalog w p h D) (e : Data f w A B p r P)
    (prior : (B.card:ℤ) ≤ N) (big : threshold p h N D < P)
    (full : ((D p:ℤ)-1)*r+p-1 < P) :
    ∃ (g : G) (Q : Type) (_ : AddCommGroup Q) (π : G →+ Q),
      Axis w g π ∧ Cap Q (D p) ∧ B.card = D p ∧ (p:ℤ) < 2*w g ∧
      (∀ i ∈ A, f i = g) ∧ Atom (fun i => π (f i)) B := by
  obtain ⟨g,Q,inst,π,_,_,a,cap,made⟩ := book.choose e big
  refine ⟨g,Q,inst,π,a,cap,?_⟩
  exact e.rigid made a cap (book.uniform (by have := e.hp; omega)) prior
    ((le_max_right _ _).trans_lt big) full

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

variable {ι G : Type} [AddCommGroup G]
variable {s : Finset ι} {p d n : ℕ} {f : ι → G}

def Finds (G : Type) [AddCommGroup G] (p d : ℕ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → G), d+p ≤ s.card →
    ∃ t ⊆ s, t.Nonempty ∧ (∑ i ∈ t, f i) = 0 ∧ t.card ≤ p

theorem has_zero (cap : Cap G d) (many : d ≤ s.card) (f : ι → G) :
    ∃ t ⊆ s, Atom f t := by
  by_contra deny
  apply many.not_gt
  apply short cap (q := f)
  intro t ts live z
  obtain ⟨i,hi⟩ := live
  obtain ⟨u,ut,_,a⟩ := marked z hi
  exact deny ⟨u,ut.trans ts,a⟩

theorem standard (cap : Cap G d) : Finds G d d := by
  intro α s f many
  obtain ⟨t,sub,a⟩ := has_zero cap (by omega : d ≤ s.card) f
  exact ⟨t,sub,a.nonempty,a.zero,cap α t f a⟩

structure Blocks (f : ι → G) (s : Finset ι) (B : Finset (Finset ι)) : Prop where
  sub : ∀ t ∈ B, t ⊆ s
  live : ∀ t ∈ B, t.Nonempty
  zero : ∀ t ∈ B, (∑ i ∈ t, f i) = 0
  separate : (B : Set (Finset ι)).PairwiseDisjoint id

theorem grab (cap : Cap G d) (small : Finds G p d) (f : ι → G)
    (big : d+n*p ≤ s.card) :
    ∃ B, Blocks f s B ∧ B.card = n+1 := by
  induction n generalizing s with
  | zero =>
    obtain ⟨t,sub,a⟩ := has_zero cap (show d ≤ s.card by omega) f
    exact ⟨{t},⟨by simpa using sub,by simpa using a.nonempty,by simpa using a.zero,by simp⟩,card_singleton t⟩
  | succ n ih =>
    rw [Nat.succ_mul] at big
    obtain ⟨t,ts,live,zero,few⟩ := small ι s f (by omega)
    obtain ⟨B,h,size⟩ := ih (s := s \ t) (by rw [card_sdiff_of_subset ts]; omega)
    have dis (u : Finset ι) (hu : u ∈ B) : Disjoint t u :=
      disjoint_of_subset_right (h.sub u hu) disjoint_sdiff
    have out : t ∉ B := fun hit => live.ne_empty (disjoint_self.mp (dis t hit))
    refine ⟨insert t B,⟨?_,?_,?_,?_⟩,by rw [card_insert_of_notMem out,size]⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|old
      · exact ts
      exact (h.sub u old).trans sdiff_subset
    · intro u hu
      rcases mem_insert.mp hu with rfl|old
      · exact live
      exact h.live u old
    · intro u hu
      rcases mem_insert.mp hu with rfl|old
      · exact zero
      exact h.zero u old
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
    · exact (ne rfl).elim
    · exact dis _ b
    · exact (dis _ a).symm
    exact h.separate a b ne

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

variable {ι G H K Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup Q]
variable {s : Finset ι} {p d e : ℕ} {B : Finset (Finset ι)}

theorem Blocks.translate {f : ι → H} (blocks : Blocks f s B)
    (q : ι → Q) (lift : K →+ Q) (exists_k : ∀ t ∈ B, ∃ k, lift k = ∑ i ∈ t, q i)
    (free : Avoids q s) (cap : Cap K e) : B.card < e := by
  have each (t : Finset ι) : ∃ k, t ∈ B → lift k = ∑ i ∈ t, q i := by
    by_cases hit : t ∈ B
    · obtain ⟨k,z⟩ := exists_k t hit
      exact ⟨k,fun _ => z⟩
    exact ⟨0,fun h => (hit h).elim⟩
  choose a ha using each
  apply short cap (q := a)
  intro T tb ne z
  have sep : (T : Set (Finset ι)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr tb) blocks.separate
  obtain ⟨t,ht⟩ := ne
  have sub : T.biUnion id ⊆ s := biUnion_subset.mpr (fun u hu => blocks.sub u (tb hu))
  apply free _ sub ((blocks.live _ (tb ht)).mono (subset_biUnion_of_mem id ht))
  rw [sum_biUnion sep]
  calc
    _ = ∑ u ∈ T, lift (a u) := sum_congr rfl (fun u hu => (ha u (tb hu)).symm)
    _ = 0 := by rw [← map_sum,z,map_zero]

theorem descent (π : G →+ Q) (onto : Function.Surjective π)
    (φ : G →+ H) (lift : K →+ Q) (factor : ∀ z, φ z = 0 → ∃ k, lift k = π z)
    (cap : Cap H d) (small : Finds H p d) (last : Cap K e) :
    Cap Q (d+(e-1)*p) := by
  intro α t q atom
  obtain ⟨i,hi⟩ := atom.nonempty
  have away : Avoids q (t.erase i) := by
    intro u sub live z
    have eq := atom.least _ (sub.trans (erase_subset _ _)) live z
    exact notMem_erase _ _ (sub (eq.symm ▸ hi))
  by_contra! too
  have many := card_erase_add_one hi
  let f := fun j => Function.surjInv onto (q j)
  have z (j : α) : π (f j) = q j := Function.surjInv_eq onto _
  obtain ⟨B,h,size⟩ := grab cap small (fun j => φ (f j))
    (show d+(e-1)*p ≤ (t.erase i).card by omega)
  have each (u : Finset α) (hu : u ∈ B) : ∃ k, lift k = ∑ j ∈ u, q j := by
    obtain ⟨k,y⟩ := factor (∑ j ∈ u, f j) (by rw [map_sum]; exact h.zero _ hu)
    exact ⟨k,by rw [y,map_sum]; exact sum_congr rfl (fun j _ => z j)⟩
  have few := h.translate q lift each away last
  omega

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Transfer

noncomputable section

variable {ι G H K Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup Q]
variable {f : ι → H} {v : ι → G} {s : Finset ι} {k m n r d : ℕ}

def Brief (H : Type) [AddCommGroup H] (k m : ℕ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → H), m ≤ s.card →
    ∃ t ⊆ s, t.Nonempty ∧ (∑ i ∈ t, f i) = 0 ∧ t.card ≤ k

theorem brief (cap : Cap H m) : Brief H m m := by
  intro α t q large
  obtain ⟨u,ut,a⟩ := has_zero cap large q
  exact ⟨u,ut,a.nonempty,a.zero,cap _ _ _ a⟩

def credit (k : ℕ) (f : ι → H) (s : Finset ι) : ℕ :=
  ∑ i ∈ s, if f i = 0 then k else 1

theorem credit_ge (hk : 0 < k) (f : ι → H) (s : Finset ι) :
    s.card ≤ credit k f s := by
  unfold credit
  calc
    _ = ∑ _i ∈ s, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => by split <;> omega

theorem Brief.one (h : Brief H k m) (many : m ≤ credit k f s) :
    ∃ t ⊆ s, t.Nonempty ∧ (∑ i ∈ t, f i) = 0 ∧ credit k f t ≤ k := by
  by_cases hit : ∃ i ∈ s, f i = 0
  · obtain ⟨i,hi,z⟩ := hit
    exact ⟨{i},singleton_subset_iff.mpr hi,singleton_nonempty _,by simp [z],by simp [credit,z]⟩
  have eq (t : Finset ι) (sub : t ⊆ s) : credit k f t = t.card := by
    unfold credit
    rw [sum_congr rfl (fun i hi => ite_eq_right (show f i ≠ 0 from fun z => hit ⟨i,sub hi,z⟩))]
    simp
  rw [eq _ Subset.rfl] at many
  obtain ⟨t,sub,live,z,le⟩ := h ι s f many
  exact ⟨t,sub,live,z,by rwa [eq t sub]⟩

theorem Brief.pack (h : Brief H k m) (hk : 0 < k) (many : m+n*k ≤ credit k f s) :
    ∃ B, Blocks f s B ∧ B.card = n+1 ∧ ∀ t ∈ B, t.card ≤ k := by
  induction n generalizing s with
  | zero =>
    obtain ⟨u,us,live,z,le⟩ := h.one (show m ≤ credit k f s by omega)
    have few := (credit_ge hk f u).trans le
    exact ⟨{u},⟨by simpa using us,by simpa using live,by simpa using z,by simp⟩,
      card_singleton u,by simpa using few⟩
  | succ n ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨u,us,live,z,le⟩ := h.one (show m ≤ credit k f s by omega)
    have eq : credit k f (s \ u) + credit k f u = credit k f s := sum_sdiff us
    obtain ⟨B,hB,size,short⟩ := ih (s := s \ u) (by omega)
    have dis (t : Finset ι) (ht : t ∈ B) : Disjoint u t :=
      disjoint_of_subset_right (hB.sub t ht) disjoint_sdiff
    have out : u ∉ B := fun hit => live.ne_empty (disjoint_self.mp (dis u hit))
    refine ⟨insert u B,⟨?_,?_,?_,?_⟩,by rw [card_insert_of_notMem out,size],?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|old
      · exact us
      exact (hB.sub t old).trans sdiff_subset
    · intro t ht
      rcases mem_insert.mp ht with rfl|old
      · exact live
      exact hB.live t old
    · intro t ht
      rcases mem_insert.mp ht with rfl|old
      · exact z
      exact hB.zero t old
    · intro t ht v hv ne
      rcases mem_insert.mp ht with rfl|a <;> rcases mem_insert.mp hv with rfl|b
      · exact (ne rfl).elim
      · exact dis _ b
      · exact (dis _ a).symm
      exact hB.separate a b ne
    intro t ht
    rcases mem_insert.mp ht with rfl|old
    · exact (credit_ge hk _ _).trans le
    exact short t old

theorem descend (π : G →+ Q) (φ : G →+ H) (lift : K →+ Q)
    (factor : ∀ z, φ z = 0 → ∃ a, lift a = π z)
    (first : Brief H k m) (hk : 0 < k) (last : Brief K r d)
    (big : m+(d-1)*k ≤ credit k (fun i => φ (v i)) s) :
    ∃ t ⊆ s, t.Nonempty ∧ π (∑ i ∈ t, v i) = 0 ∧ t.card ≤ r*k := by
  obtain ⟨B,h,size,few⟩ := first.pack hk big
  have each (u : Finset ι) : ∃ a, u ∈ B → lift a = π (∑ i ∈ u, v i) := by
    by_cases hit : u ∈ B
    · obtain ⟨a,e⟩ := factor (∑ i ∈ u, v i) (by rw [map_sum]; exact h.zero _ hit)
      exact ⟨a,fun _ => e⟩
    exact ⟨0,fun t => (hit t).elim⟩
  choose a ha using each
  obtain ⟨T,tb,live,z,le⟩ := last _ B a (by omega)
  have sep : (T : Set (Finset ι)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr tb) h.separate
  obtain ⟨u,hu⟩ := live
  refine ⟨T.biUnion id,biUnion_subset.mpr (fun t ht => h.sub t (tb ht)),
    (h.live u (tb hu)).mono (subset_biUnion_of_mem id hu),?_,?_⟩
  · rw [sum_biUnion sep,map_sum]
    simp only [id_eq]
    rw [sum_congr rfl (fun t ht => (ha t (tb ht)).symm),
      ← map_sum,z,map_zero]
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _t ∈ T, k := sum_le_sum fun t ht => few t (tb ht)
    _ = T.card*k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ le

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q]
variable {g : ℤ × H} {π : ℤ × H →+ Q}

def step (H : Type) [AddCommGroup H] : ℤ × H →+ ℤ := AddMonoidHom.fst ℤ H

theorem first (y : ℤ × H) : step H y = y.1 := rfl

def project (g : ℤ × H) : ℤ × H →+ ((ℤ × H) ⧸ AddSubgroup.zmultiples g) :=
  QuotientAddGroup.mk' _

theorem surject (g : ℤ × H) : Function.Surjective (project g) :=
  QuotientAddGroup.mk'_surjective _

theorem line (pos : 0 < g.1) : Axis (step H) g (project g) := by
  refine ⟨pos,?_⟩
  intro z
  rw [project,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff]
  exact exists_congr (fun _ => eq_comm)

theorem Axis.shift (a : Axis (step H) g π) (z : ℤ × H) (k : ℤ) :
    π (z-k • g) = π z := by
  rw [map_sub,map_zsmul,a.vanish,smul_zero,sub_zero]

theorem first_shift (z g : ℤ × H) (k : ℤ) : (z-k • g).1 = z.1-k*g.1 := by
  change step H (z-k • g) = _
  rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,first,first]

theorem Axis.window (a : Axis (step H) g π) (onto : Function.Surjective π)
    (q : Q) (L : ℤ) : ∃ z, π z = q ∧ L ≤ z.1 ∧ z.1 < L+g.1 := by
  obtain ⟨y,rfl⟩ := onto q
  let k := (y.1-L)/g.1
  refine ⟨y-k • g,a.shift y k,?_⟩
  have pos : 0 < g.1 := a.pos
  have e := Int.emod_add_mul_ediv (y.1-L) g.1
  have lo := Int.emod_nonneg (y.1-L) pos.ne'
  have hi := Int.emod_lt_of_pos (y.1-L) pos
  rw [first_shift,mul_comm k]
  dsimp only [k]
  omega

theorem Axis.window_unique (a : Axis (step H) g π) {y z : ℤ × H} {L : ℤ}
    (yl : L ≤ y.1) (yh : y.1 < L+g.1) (zl : L ≤ z.1) (zh : z.1 < L+g.1)
    (same : π y = π z) : y = z := by
  obtain ⟨k,e⟩ := (a.kernel (y-z)).mp (by rw [map_sub,same,sub_self])
  have value := congrArg (step H) e
  rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,first,first,first] at value
  have pos : 0 < g.1 := a.pos
  have low : -1 < k := (mul_lt_mul_iff_left₀ pos).mp (by rw [neg_one_mul,← value]; omega)
  have high : k < 1 := (mul_lt_mul_iff_left₀ pos).mp (by rw [one_mul,← value]; omega)
  rw [show k = 0 by omega,zero_smul] at e
  exact sub_eq_zero.mp e

theorem Axis.size [Fintype H] (a : Axis (step H) g π) (onto : Function.Surjective π) :
    ∃ _ : Fintype Q, (Fintype.card Q:ℤ) = g.1*Fintype.card H := by
  let map : Fin g.1.toNat × H → Q := fun t => π (t.1.val,t.2)
  have pos : 0 < g.1 := a.pos
  have sur : Function.Surjective map := by
    intro q
    obtain ⟨⟨z,b⟩,eq,lo,hi⟩ := a.window onto q 0
    change 0 ≤ z at lo
    change z < 0+g.1 at hi
    refine ⟨(⟨z.toNat,by omega⟩,b),?_⟩
    change π ((z.toNat:ℤ),b) = q
    rwa [Int.toNat_of_nonneg lo]
  have inj : Function.Injective map := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have zi := i.isLt
    have zj := j.isLt
    have same : ((i.val:ℤ),x) = ((j.val:ℤ),y) :=
      a.window_unique (L := 0) (by simp) (by dsimp; omega) (by simp) (by dsimp; omega) eq
    simp only [Prod.mk.injEq,Int.ofNat_inj] at same
    exact Prod.ext (Fin.ext same.1) same.2
  let _ : Fintype Q := Fintype.ofSurjective map sur
  refine ⟨inferInstance,?_⟩
  rw [← Fintype.card_congr (Equiv.ofBijective _ ⟨inj,sur⟩),Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,Int.toNat_of_nonneg pos.le]

end Tail

end

end QuotaMoves
end
