import Conjectures.Goldbach.SurplusAffineHingeSize.Band

/-!
# Reflecting a hinge when adjoining the last prime

Subtract the signed reflection of the hinge from the original one.
In rank zero the difference is affine. Adjoining each new prime takes
one finite difference, so only ranks zero and one require a correction.
-/
noncomputable section
open Finset
open scoped Classical
namespace SASH

def corr (N : ℕ) (e : Finset ℕ) : ℝ :=
  if e.card = 0 then 2 else if e.card = 1 then ∑ p ∈ e, lx N p else 0

set_option maxHeartbeats 2500000 in
lemma cut_insert {e : Finset ℕ} {p : ℕ} (hp : p ∉ e) (x : ℕ → ℝ) (b : ℝ) :
    cut x (insert p e) b = cut x e b - cut x e (b - x p) := by
  unfold cut
  rw [sum_powerset_insert hp, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hps : p ∉ s := fun h => hp (mem_powerset.mp hs h)
  rw [card_insert_of_notMem hps, sum_insert hps,pow_succ,← sub_sub]
  ring

set_option maxHeartbeats 2500000 in
private lemma reflect_identity (x : ℕ → ℝ) (e : Finset ℕ) (t : ℝ) :
    cut x e ((∑ p ∈ e, x p) - t) =
      (-1:ℝ)^e.card * cut x e t +
        (if e.card = 0 then -t else if e.card = 1 then ∑ p ∈ e, x p else 0) := by
  induction e using Finset.induction_on generalizing t with
  | empty =>
    simp only [cut,powerset_empty,sum_singleton,card_empty,pow_zero,one_mul,sum_empty,
      sub_zero,zero_sub,↓reduceIte]
    rcases le_total t 0 with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]; ring
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]; ring
  | @insert p e hp ih =>
    rw [sum_insert hp,card_insert_of_notMem hp,cut_insert hp,cut_insert hp]
    rw [show x p + (∑ r ∈ e, x r) - t - x p = (∑ r ∈ e, x r) - t by ring,
      show x p + (∑ r ∈ e, x r) - t = (∑ r ∈ e, x r) - (t - x p) by ring,
      ih (t-x p),ih t,pow_succ]
    by_cases h : e.card = 0
    · rw [card_eq_zero.mp h]
      simp only [card_empty,sum_empty,zero_add,↓reduceIte,one_ne_zero]
      ring
    · simp only [Nat.succ_ne_zero,Nat.succ_inj,h,↓reduceIte]
      ring

set_option maxHeartbeats 2500000 in
theorem reflect (N m q : ℕ) (hm : 1 ≤ m) (hq : q.Prime) (hqm : ¬q ∣ m)
    (hn : 1 ≤ N) (b : ℝ)
    (hb : |lx N q + (∑ p ∈ m.primeFactors, lx N p) - b| ≤ 2) :
    |cut (lx N) (m*q).primeFactors b| ≤ |cut (lx N) m.primeFactors b| +
      |cut (lx N) m.primeFactors (lx N q + (∑ p ∈ m.primeFactors, lx N p) - b)| +
      corr N m.primeFactors := by
  let e := m.primeFactors
  let t := lx N q + (∑ p ∈ e, lx N p) - b
  have hq' : q ∉ e := fun h => hqm (Nat.mem_primeFactors.mp h).2.1
  have he : (m*q).primeFactors = insert q e := by
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero,hq.primeFactors,union_comm,singleton_union]
  have hcorr :
      |if e.card = 0 then -t else if e.card = 1 then ∑ p ∈ e, lx N p else 0| ≤
        corr N e := by
    unfold corr
    split_ifs
    · exact (abs_neg t).le.trans hb
    · apply (abs_of_nonneg _).le
      apply sum_nonneg
      intro p hp
      exact div_nonneg (Energy.logp (Nat.mem_primeFactors.mp hp).1).le
        (Real.log_nonneg (by exact_mod_cast hn))
    · exact (abs_zero).le
  rw [he,cut_insert hq',show b - lx N q = (∑ p ∈ e, lx N p) - t by unfold t; ring,
    reflect_identity]
  refine (abs_sub _ _).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact add_le_add le_rfl hcorr

set_option maxHeartbeats 2500000 in
private lemma corr_exact (N : ℕ) (P : Finset ℕ) :
    ∑ e ∈ P.powerset, wt e * corr N e = 2 + ∑ p ∈ P, v p * lx N p := by
  induction P using Finset.induction_on with
  | empty => simp [wt,corr]
  | @insert p P hp ih =>
    rw [sum_powerset_insert hp,ih,sum_insert hp]
    have hm : ∑ e ∈ P.powerset, wt (insert p e) * corr N (insert p e) = v p * lx N p := by
      rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
      · simp [wt,corr]
      intro e he he'
      have hpe : p ∉ e := fun h => hp (mem_powerset.mp he h)
      have hc : e.card ≠ 0 := fun h => he' (card_eq_zero.mp h)
      simp [corr,card_insert_of_notMem hpe,hc]
    rw [hm]
    ring

set_option maxHeartbeats 2500000 in
theorem corr_le {N : ℕ} (hn : 3 ≤ N) :
    ∑ e ∈ (Nat.primesLE N).powerset, wt e * corr N e ≤ 14 := by
  have hs : Energy.small N 1 = Nat.primesLE N := by
    unfold Energy.small
    refine filter_true_of_mem ?_
    intro p hp
    simpa [Energy.z] using (Nat.mem_primesLE.mp hp).1
  have h := Energy.small_sum hn (T := 1) le_rfl
  rw [hs] at h
  simp only [Energy.t,Nat.cast_one,one_mul] at h
  rw [corr_exact]
  unfold lx
  linarith

theorem corr_sum : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
    ∑ e ∈ (Nat.primesLE N).powerset, wt e * corr N e ≤ C :=
  ⟨14,by norm_num,fun _ hn => corr_le hn⟩

end SASH
