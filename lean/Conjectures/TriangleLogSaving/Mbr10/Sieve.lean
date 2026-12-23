import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical Topology
noncomputable section
namespace MBR.Sieve

def live {m : ℕ} (r : ℤ) (p : ZMod m × ZMod m) : ℝ :=
  if IsUnit (p.1*p.2 + r) then 1 else 0

theorem live_nn {m : ℕ} (r : ℤ) (p : ZMod m × ZMod m) : 0 ≤ live r p := by
  unfold live
  split <;> norm_num

def score (m : ℕ) [NeZero m] (r : ℤ) : ℝ :=
  ∑ p : ZMod m × ZMod m, live r p

theorem score_nn (m : ℕ) [NeZero m] (r : ℤ) : 0 ≤ score m r :=
  sum_nonneg fun _ _ => live_nn _ _

theorem score_le (m : ℕ) [NeZero m] (r : ℤ) : score m r ≤ (m:ℝ)^2 := by
  apply (sum_le_sum (s:=(univ : Finset (ZMod m × ZMod m))) (g:=fun _ => (1:ℝ))
    (f:=live r) (by intro p _; unfold live; split <;> norm_num)).trans_eq
  simp [Fintype.card_prod,ZMod.card,sq]

theorem score_prime {p : ℕ} [NeZero p] (hp : p.Prime) (r : ℤ) :
    score p r ≤ (p:ℝ)^2 * Real.exp (-(1/p)/2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrow (a : ZMod p) :
      (∑ b : ZMod p, live r (a,b)) ≤ (p:ℝ) - 1 + if a = 0 then 1 else 0 := by
    let c : ZMod p := -(r:ZMod p)/a
    have h (b : ZMod p) :
        live r (a,b) ≤ 1 - (if b = c then (if a = 0 then 0 else 1) else 0) := by
      by_cases ha : a = 0
      · simp only [ha,↓reduceIte,ite_self,sub_zero]
        unfold live
        split <;> norm_num
      by_cases hb : b = c
      · have he : a*b+(r:ZMod p) = 0 := by
          rw [hb,show c = -(r:ZMod p)/a from rfl,mul_div_cancel₀ _ ha,neg_add_cancel]
        simp [live,ha,hb,show a*c+(r:ZMod p) = 0 by rw [←hb,he]]
      · simp only [hb,↓reduceIte,sub_zero]
        unfold live
        split <;> norm_num
    apply (sum_le_sum (s:=univ) (fun b _ => h b)).trans_eq
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
      sum_ite_eq',mem_univ,ite_true]
    split <;> ring
  have h1 : score p r ≤ (p:ℝ)*((p:ℝ)-1) + 1 := by
    rw [score,Fintype.sum_prod_type]
    apply (sum_le_sum (fun a _ => hrow a)).trans_eq
    simp [sum_add_distrib,ZMod.card,mul_sub]
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ)<p := by linarith
  apply h1.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(1/(p:ℝ))/2)) (sq_nonneg _))
  field_simp
  nlinarith

def splitPair {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n) × ZMod (m*n)) ≃ ((ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
  ((ZMod.chineseRemainder h).toEquiv.prodCongr
    (ZMod.chineseRemainder h).toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)

theorem score_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (r : ℤ) :
    score (m*n) r ≤ score m r * score n r := by
  let f (z : (ZMod m × ZMod m) × (ZMod n × ZMod n)) := live r z.1 * live r z.2
  have he : score m r * score n r = ∑ z, f z := by
    rw [Fintype.sum_prod_type,score,score,sum_mul]
    simp_rw [f,mul_sum]
  rw [he,←(splitPair h).sum_comp f]
  apply sum_le_sum
  intro z _
  let e := ZMod.chineseRemainder h
  change live r z ≤ live r ((e z.1).1,(e z.2).1) * live r ((e z.1).2,(e z.2).2)
  by_cases hy : IsUnit (z.1*z.2 + r)
  · have hu := hy.map e
    rw [map_add,map_mul,map_intCast,Prod.isUnit_iff] at hu
    have h1 : IsUnit ((e z.1).1*(e z.2).1 + r) := hu.1
    have h2 : IsUnit ((e z.1).2*(e z.2).2 + r) := hu.2
    simp [live,hy,h1,h2]
  · rw [live,ite_eq_right hy]
    exact mul_nonneg (live_nn _ _) (live_nn _ _)

def modulus (s : Finset Nat.Primes) := ∏ p ∈ s, p.val

theorem modulus_pos (s : Finset Nat.Primes) : 0 < modulus s :=
  prod_pos fun p _ => p.property.pos

theorem score_mod (s : Finset Nat.Primes) (r : ℤ) :
    ∀ m : ℕ, [NeZero m] → m = modulus s →
    score m r ≤ (m:ℝ)^2 * Real.exp (-(∑ p ∈ s, 1/(p.val:ℝ))/2) := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm _
    simpa using score_le m r
  | @insert p s hp ih =>
    intro m hm e
    rw [modulus,prod_insert hp] at e
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    have : NeZero (modulus s) := ⟨(modulus_pos s).ne'⟩
    have ht : p.val.Coprime (modulus s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes p.property q.property).mpr fun hv =>
        hp ((Subtype.ext hv : p = q).symm ▸ hq)
    change m = p.val * modulus s at e
    subst m
    apply (score_mul ht r).trans
    apply (mul_le_mul (score_prime p.property r)
      (ih _ rfl) (score_nn _ _) (by positivity)).trans_eq
    rw [Nat.cast_mul,sum_insert hp,neg_add,add_div,Real.exp_add]
    ring

theorem small_mod {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∃ _hm : NeZero m, ∀ r : ℤ, score m r ≤ (m:ℝ)^2 * ε := by
  have hu : ∃ s : Finset Nat.Primes, -2*log ε < ∑ p ∈ s, 1/(p.val:ℝ) := by
    by_contra! hv
    apply Nat.Primes.not_summable_one_div
    exact summable_of_sum_le (fun p => by dsimp; positivity) hv
  obtain ⟨s,hs⟩ := hu
  have : NeZero (modulus s) := ⟨(modulus_pos s).ne'⟩
  refine ⟨modulus s,inferInstance,fun r => (score_mod s r _ rfl).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Real.exp_le_exp.mpr (show -(∑ p ∈ s, 1/(p.val:ℝ))/2 ≤ log ε by
    linarith)).trans_eq (Real.exp_log he)

end MBR.Sieve
end
