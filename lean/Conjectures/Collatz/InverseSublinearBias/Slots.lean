import Conjectures.Collatz.InverseSublinearBias.Phase
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
open Finset
namespace SubBias

/-- 位置右边还有多少个选中的位置。 -/
def later (S : Finset ℕ) (i : ℕ) := (S.filter (fun j => i < j)).card
def digits (S : Finset ℕ) : ℕ := ∑ i ∈ S, 3^(later S i) * 2^i

def amplitude (k h : ℕ) (y : ℝ) : ℂ :=
  ∑ S ∈ (range (h-1)).powersetCard (k-1), ep (y * digits S)

def coeff (k h : ℕ) (y : ℝ) : ℂ :=
  if h = 0 then 0 else ep (-y*3^(k-1)) * amplitude k h (-2*y)

lemma digits_new {n : ℕ} {S : Finset ℕ} (h : S ⊆ range n) :
    digits (insert n S) = 2^n+3*digits S := by
  have e : n ∉ S := fun hn => (Nat.lt_irrefl n) (mem_range.mp (h hn))
  have v : later (insert n S) n = 0 := by
    rw [later,filter_insert,ite_eq_right (lt_irrefl _)]
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr
      (fun i hi => not_lt.mpr (mem_range.mp (h hi)).le))
  rw [digits,sum_insert e,v,pow_zero,one_mul,digits,mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hh : later (insert n S) i = later S i + 1 := by
    rw [later,filter_insert,ite_eq_left (mem_range.mp (h hi)),
      card_insert_of_notMem (fun hj => e (mem_filter.mp hj).1)]
    rfl
  rw [hh,pow_succ',mul_assoc]

lemma sum_insert_top {R : Type} [AddCommMonoid R] (k n : ℕ) (f : Finset ℕ → R) :
    ∑ S ∈ (range (n+1)).powersetCard (k+1), f S =
      (∑ S ∈ (range n).powersetCard (k+1), f S) +
      ∑ S ∈ (range n).powersetCard k, f (insert n S) := by
  have h {T : Finset ℕ} {l : ℕ} (ht : T ∈ (range n).powersetCard l) : n ∉ T :=
    fun he => (notMem_range_self (n:=n)) ((mem_powersetCard.mp ht).1 he)
  rw [range_add_one,powersetCard_succ_insert notMem_range_self,sum_union,sum_image]
  · intro a ha b hb e
    simpa only [erase_insert (h ha),erase_insert (h hb)] using congrArg (fun u : Finset ℕ => u.erase n) e
  · refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact h hu (mem_insert_self _ _)

lemma amplitude_next (k n : ℕ) (y : ℝ) :
    amplitude (k+2) (n+2) y =
      amplitude (k+2) (n+1) y + ep (y*2^n)*amplitude (k+1) (n+1) (3*y) := by
  unfold amplitude
  rw [show k+2-1=k+1 by omega, show n+2-1=n+1 by omega,
    Nat.add_sub_cancel, Nat.add_sub_cancel,sum_insert_top,mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [digits_new (mem_powersetCard.mp hS).1, ←ep_add]
  push_cast
  congr 1
  ring

lemma coeff_next {k h : ℕ} (hk : 0 < k) (hh : 0 < h) (y : ℝ) :
    coeff (k+1) (h+1) y = coeff (k+1) h y + coeff k h (3*y) * ep (-y*2^h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have v : -(3*y)*3^k = -y*3^(k+1) := by ring
  simp only [coeff,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
  rw [amplitude_next, mul_add, v,show 3*(-2*y) = -2*(3*y) by ring,
    show -2*y*2^n = -y*2^(n+1) by ring]
  ring

lemma coeff_one (n : ℕ) (y : ℝ) : coeff 1 (n+1) y = ep (-y) := by
  simp [coeff,amplitude,digits,ep_zero]

lemma coeff_mod (k h : ℕ) (x : ℝ) (n : ℕ) : coeff k h (x+n) = coeff k h x := by
  unfold coeff amplitude
  have e (l : ℕ) : ep (-2*(x+n)*l) = ep (-2*x*l) := by
    apply ep_mod (-2*(n:ℤ)*l)
    push_cast
    ring
  have v : ep (-(x+n)*3^(k-1)) = ep (-x*3^(k-1)) := by
    apply ep_mod (-(n:ℤ)*3^(k-1))
    push_cast
    ring
  simp_rw [e,v]

lemma coeff_short {k : ℕ} (hk : 0 < k) (y : ℝ) : coeff (k+1) 1 y = 0 := by
  have e : (range (1-1)).powersetCard (k+1-1) = ∅ := by
    rw [←card_eq_zero,card_powersetCard,card_range]
    exact Nat.choose_eq_zero_of_lt (by omega)
  simp only [coeff,amplitude,e,sum_empty,mul_zero,ite_self]

end SubBias
