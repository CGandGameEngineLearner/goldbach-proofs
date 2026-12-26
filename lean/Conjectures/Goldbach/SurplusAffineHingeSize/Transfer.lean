import Conjectures.Goldbach.SurplusAffineHingeSize.EnergyDefs

open Finset
open scoped Classical
noncomputable section
namespace SASH
namespace EulerTransfer

-- k records the exponent minus one at a prime in the support.
def localMass (p k : ℕ) : ℝ :=
  1.01^(k+1) / ((p:ℝ)^k * ((p-1:ℕ):ℝ))

lemma local_nonneg (p k : ℕ) : 0 ≤ localMass p k := by
  unfold localMass
  positivity

set_option maxHeartbeats 2500000 in
lemma local_sum {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ k ∈ range N, localMass p k) ≤ v p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  have h2' : 0 < (p:ℝ) - 1.01 := by linarith
  have hloc (k : ℕ) : localMass p k =
      v p * (1.01/(p:ℝ))^k - v p * (1.01/(p:ℝ))^(k+1) := by
    rw [localMass, Nat.cast_sub hp.pos, Nat.cast_one, pow_succ, pow_succ, div_pow,v]
    field_simp
  simp_rw [hloc]
  rw [sum_range_sub',pow_zero,mul_one]
  exact sub_le_self _ (mul_nonneg (Energy.v_pos hp).le (by positivity))

def weight (m : ℕ) : ℝ := 1.01^m.primeFactorsList.length / (m.totient:ℝ)

def enc (e : Finset ℕ) (m : ℕ) : ∀ p ∈ e, ℕ := fun p _ => m.factorization p - 1

def mass (e : Finset ℕ) (k : ∀ p ∈ e, ℕ) : ℝ :=
  ∏ p ∈ e.attach, localMass p.1 (k p.1 p.2)

lemma exp_pos {p m : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨pr,dv,hz⟩ := Nat.mem_primeFactors.mp hp
  exact pr.factorization_pos_of_dvd hz dv

set_option maxHeartbeats 2500000 in
lemma weight_eq {m : ℕ} (hm : 0 < m) :
    weight m = mass m.primeFactors (enc m.primeFactors m) := by
  have len : m.primeFactorsList.length = ∑ p ∈ m.primeFactors, m.factorization p := by
    rw [← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_eq_sum_factorization,
      Finsupp.sum,Nat.support_factorization]
  unfold mass enc weight
  rw [len,Nat.totient_eq_prod_factorization hm.ne',Finsupp.prod,Nat.support_factorization,
    Nat.cast_prod, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
  rw [← prod_attach]
  refine prod_congr rfl fun p _ => ?_
  rw [localMass,Nat.sub_add_cancel (exp_pos p.2),Nat.cast_mul,Nat.cast_pow]

set_option maxHeartbeats 2500000 in
lemma recover {m : ℕ} {e : Finset ℕ} (hm : 0 < m) (he : m.primeFactors = e) :
    ∏ p ∈ e.attach, p.val ^ (enc e m p.val p.property + 1) = m := by
  subst e
  refine Eq.trans (b := ∏ p ∈ m.primeFactors.attach, p.val ^ m.factorization p.val) ?_ ?_
  · refine prod_congr rfl fun p _ => ?_
    rw [enc,Nat.sub_add_cancel (exp_pos p.property)]
  · rw [prod_attach m.primeFactors (fun p => p ^ m.factorization p)]
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm.ne'

set_option maxHeartbeats 2500000 in
lemma by_support (N : ℕ) {e : Finset ℕ} (he : e ∈ (Nat.primesLE N).powerset) :
    (∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors = e), weight m) ≤ ∏ p ∈ e, v p := by
  let s := (Icc 1 N).filter (fun m => m.primeFactors = e)
  let A := e.pi (fun _ => range N)
  have hsub : s.image (enc e) ⊆ A := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,hN⟩ := mem_Icc.mp (mem_filter.mp hm).1
    exact mem_pi.mpr fun p _ => mem_range.mpr
      ((Nat.sub_le _ 1).trans_lt ((Nat.factorization_lt p (by omega : m ≠ 0)).trans_le hN))
  have inj : Set.InjOn (enc e) (s : Set ℕ) := by
    intro m hm n hn h
    obtain ⟨im,em⟩ := mem_filter.mp hm
    obtain ⟨in',en⟩ := mem_filter.mp hn
    rw [← recover (mem_Icc.mp im).1 em, ← recover (mem_Icc.mp in').1 en]
    rw [h]
  calc
    _ = ∑ k ∈ s.image (enc e), mass e k := by
      rw [sum_image inj]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨im,em⟩ := mem_filter.mp hm
      rw [weight_eq (mem_Icc.mp im).1]
      subst e
      rfl
    _ ≤ ∑ k ∈ A, mass e k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg fun _ _ => local_nonneg _ _)
    _ = ∏ p ∈ e, ∑ k ∈ range N, localMass p k := (prod_sum e (fun _ => range N) localMass).symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => local_nonneg _ _)
      (fun _ h => local_sum (Nat.mem_primesLE.mp (mem_powerset.mp he h)).2 N)

end EulerTransfer

open EulerTransfer in
set_option maxHeartbeats 2500000 in
theorem transfer (N : ℕ) (_hN : 1 ≤ N) (f : Finset ℕ → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (∑ m ∈ Icc 1 N, (1.01:ℝ)^m.primeFactorsList.length / (m.totient:ℝ) * f m.primeFactors) ≤
    ∑ e ∈ (Nat.primesLE N).powerset, (∏ p ∈ e, v p) * f e := by
  have hmap (m : ℕ) (hm : m ∈ Icc 1 N) : m.primeFactors ∈ (Nat.primesLE N).powerset := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    refine mem_powerset.mpr fun p hp => ?_
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 dv).trans h2, pr⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun e he => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by_support N he) (hf e))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]; rfl)

end SASH
