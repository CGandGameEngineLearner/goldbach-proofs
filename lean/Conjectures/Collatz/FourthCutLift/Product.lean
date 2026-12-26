import Conjectures.Collatz.FourthCutLift.Prefix

open Finset
open scoped Classical

namespace FourthLift

lemma block (n h x : ℕ) :
    R (n+h) x = R h (R n x) ∧ K (n+h) x = K n x + K h (R n x) := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [← Nat.add_assoc, visits, next, ih.1, ih.2, visits, next, Nat.add_assoc]
    exact ⟨rfl, rfl⟩

lemma divide_shift (n x : ℕ) :
    K n x = K n (x % 2^n) ∧
    R n x = R n (x % 2^n) + 3^(K n (x % 2^n)) * (x/2^n) := by
  have hs := shift n (x % 2^n) (x/2^n)
  rw [Nat.mod_add_div] at hs
  exact hs

lemma inj_step (n a b : ℕ) (hab : (a % 2^n,R n a) = (b % 2^n,R n b)) : a=b := by
  obtain ⟨hm,he⟩ := Prod.mk.inj hab
  rw [(divide_shift n a).2, (divide_shift n b).2, hm] at he
  have hd : a / 2^n = b / 2^n :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel he)
  calc
    a = a % 2^n + 2^n * (a / 2^n) := (Nat.mod_add_div _ _).symm
    _ = b := by rw [hm,hd,Nat.mod_add_div]

lemma index_unique (a b y : ℕ) (hal : 3^a < y) (hau : y < 2*3^a)
    (hbl : 3^b < y) (hbu : y < 2*3^b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have h1 : 3^(a+1) ≤ 3^b := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at h1
    omega
  · exact h
  · have h1 : 3^(b+1) ≤ 3^a := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at h1
    omega

def source (n h i y u : ℕ) :=
  ((I (n+h)).filter (fun x => R (n+h) x = y ∧ (K n x, R n (x % 2^n)) = (i,u)))

lemma into_product {n h i j y u x : ℕ} (hi : 0 < i)
    (hy : 3^(i+j) < y) (hy' : y < 2*3^(i+j)) (hx : x ∈ source n h i y u) :
    (x % 2^n, R n x) ∈ (front n i u) ×ˢ (fiber (S i u) j h y) := by
  obtain ⟨hm, hr, hpr⟩ := mem_filter.mp hx
  obtain ⟨hk, hu⟩ := Prod.mk.inj hpr
  have ⟨hkn,hrn⟩ := divide_shift n x
  rw [hk] at hkn
  have hf : x % 2^n ∈ front n i u :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), hkn.symm, hu⟩
  have hu' := (prefix_band hi hf).2.1
  have hlt : u < 3^i := by omega
  rw [hu,← hkn] at hrn
  have hs : S i u (R n x) := by
    unfold S
    rw [hrn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have ⟨hR,hK⟩ := block n h x
  rw [hk] at hK
  have ⟨hl,hh,_⟩ := band (n+h) x hm (by omega)
  rw [hr] at hl hh
  have hkj := index_unique _ _ _ hl hh hy hy'
  have hpos : 0 < R n x := by
    have hm' : 2^(n+h) ≤ x := (mem_Ico.mp hm).1
    have hp : 0 < x := lt_of_lt_of_le (by positivity) hm'
    by_contra! he
    have hsx := small n x
    rw [show R n x = 0 by omega, mul_zero] at hsx
    omega
  exact mem_product.mpr ⟨hf, mem.mpr ⟨hpos, hs, Nat.add_left_cancel (hK.symm.trans hkj), hR.symm.trans hr⟩⟩

lemma product_bound (n h i j y u : ℕ) (hi : 0 < i)
    (hy : 3^(i+j) < y) (hy' : y < 2*3^(i+j)) :
    (source n h i y u).card ≤ (front n i u).card * size (S i u) j h y := by
  unfold size
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => (x % 2^n,R n x)) ?_ ?_
  · exact fun x hx => into_product hi hy hy' hx
  · exact fun x _ x' _ he => inj_step n x x' he

end FourthLift
