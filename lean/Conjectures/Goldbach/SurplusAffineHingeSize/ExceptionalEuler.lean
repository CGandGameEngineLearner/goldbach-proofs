import Mathlib

/-!
For both exceptional sets we use the same finite Euler product, with weight
A ^ ω(n) * τ(n) * sqrt(n / rad(n)) / n.  The factorization map embeds the
sum in a finite product of geometric sums, with no convergence assumptions.
-/
noncomputable section
open Finset
namespace SASH.Rankin

def rad (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (p:ℝ)
def tau (n : ℕ) : ℝ := n.divisors.card

def g (A : ℝ) (p k : ℕ) : ℝ :=
  if k = 0 then 1 else
    A * ((k:ℝ)+1) * Real.sqrt ((p:ℝ)^k / p) / (p:ℝ)^k

def weight (A : ℝ) (n : ℕ) : ℝ :=
  A^n.primeFactors.card * tau n * Real.sqrt ((n:ℝ) / rad n) / n

lemma g_nonneg {A : ℝ} (ha : 0 ≤ A) (p k : ℕ) : 0 ≤ g A p k := by
  unfold g
  split <;> positivity

set_option maxHeartbeats 2500000 in
lemma rad_bounds {n : ℕ} (hn : n ≠ 0) : 0 < rad n ∧ rad n ≤ n := by
  constructor
  · exact prod_pos fun p hp => Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · unfold rad
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

set_option maxHeartbeats 2500000 in
lemma prod_eq {n : ℕ} (hn : n ≠ 0) (A : ℝ) :
    (∏ p ∈ n.primeFactors, g A p (n.factorization p)) = weight A n := by
  have he : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)) = n := by
    exact_mod_cast (show (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n from
      Nat.prod_factorization_pow_eq_self hn)
  have ht : (∏ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1)) = tau n := by
    unfold tau
    exact_mod_cast (Nat.card_divisors hn).symm
  have hs : (∏ p ∈ n.primeFactors, Real.sqrt ((p:ℝ)^(n.factorization p) / p)) =
      Real.sqrt ((n:ℝ) / rad n) := by
    rw [← Real.sqrt_prod _ (by intros; positivity),prod_div_distrib,he,rad]
  calc
    _ = ∏ p ∈ n.primeFactors, A * ((n.factorization p:ℝ)+1) *
          Real.sqrt ((p:ℝ)^(n.factorization p)/p)/(p:ℝ)^(n.factorization p) := by
      refine prod_congr rfl fun p hp => ?_
      have hk : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      simp [g,hk]
    _ = _ := by
      rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,he,ht,hs]
      rfl

set_option maxHeartbeats 2500000 in
lemma euler {X : ℕ} {s P : Finset ℕ} (hs : s ⊆ Icc 1 X)
    (hsP : ∀ n ∈ s, n.primeFactors ⊆ P) {A : ℝ} (ha : 0 ≤ A) :
    (∑ n ∈ s, weight A n) ≤ ∏ p ∈ P, ∑ k ∈ range (X+1), g A p k := by
  classical
  have hne (n : ℕ) (h : n ∈ s) : n ≠ 0 := ne_of_gt (mem_Icc.mp (hs h)).1
  let e := fun (n : ℕ) (p : ℕ) (_ : p ∈ P) => n.factorization p
  have hout (n : ℕ) (hn : n ∈ s) (p : ℕ) (hp : p ∉ P) : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (fun h => hp (hsP n hn h))
  rw [prod_sum]
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
  · intro n hn m hm he
    have hfact : n.factorization = m.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun (congrFun he p) hp
      · rw [hout n hn p hp,hout m hm p hp]
    rw [← Nat.prod_factorization_pow_eq_self (hne n hn),hfact,
      Nat.prod_factorization_pow_eq_self (hne m hm)]
  · intro a ha'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha'
    refine mem_pi.mpr fun p _ => mem_range.mpr ?_
    exact (Nat.factorization_lt p (hne n hn)).trans_le
      ((mem_Icc.mp (hs hn)).2.trans (Nat.le_succ X))
  · intro n hn
    apply le_of_eq
    change weight A n = ∏ p ∈ P.attach, g A p.val (n.factorization p.val)
    rw [prod_attach P (fun p => g A p (n.factorization p)),← prod_eq (hne n hn)]
    refine prod_subset (hsP n hn) fun p _ hp => ?_
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz,g]
  · exact fun _ _ _ => prod_nonneg fun _ _ => g_nonneg ha _ _

end SASH.Rankin
