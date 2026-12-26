import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Base

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Tests.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Transport of tests through an exact prime-power decomposition. -/
noncomputable section
open Finset Filter ChowlaPoolTypeI
open DeltaTransfer (Cancellation)
open scoped Classical
namespace OGP.Shift

variable {p j X H B k : ℕ} {s : Finset ℕ} {η R : ℝ} {g f : ℕ → ℂ}

def lift (p j : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.factorization p = 0 ∨ n.factorization p = j then f (n / p^n.factorization p) else 0

lemma lift_bdd (hp : p.Prime) (j : ℕ) (hf : Ogp.Bdd f) : Ogp.Bdd (lift p j f) := by
  have one : lift p j f 1 = 1 := by simp [lift,hf.unit]
  refine ⟨fun n => ?_,one,?_⟩
  · unfold lift
    split
    · apply hf.bd
    · simp
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Nat.coprime_zero_left] at hab
    rw [hab,one,mul_one,mul_one]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [Nat.coprime_zero_right] at hab
    rw [hab,one,one_mul,one_mul]
  have h : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_cases hpa : p ∣ a
    · exact .inr (Nat.factorization_eq_zero_of_not_dvd fun hpb =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa hpb hab)
    · exact .inl (Nat.factorization_eq_zero_of_not_dvd hpa)
  unfold lift
  rw [Nat.ordCompl_mul, hf.mul _ _ (hab.of_dvd (Nat.ordCompl_dvd a p) (Nat.ordCompl_dvd b p)),
    Nat.factorization_mul ha hb,Finsupp.add_apply]
  rcases h with h|h <;> simp [h,mul_ite,ite_mul]

def exactPart (p j : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.factorization p = j then f (n / p^n.factorization p) else 0

lemma exactPart_bound (hp : p.Prime) (j : ℕ) (hf : Ogp.Bdd f)
    (hc : Cancellation s g R) (hr : 0 ≤ R) :
    ‖∑ n ∈ s, exactPart p j f n * g n‖ ≤ 2*R := by
  have h (i : ℕ) : ‖∑ n ∈ s, lift p i f n * g n‖ ≤ R := by
    obtain ⟨bd,unit,mul⟩ := lift_bdd hp i hf
    exact hc _ bd unit mul
  by_cases hj : j = 0
  · subst j
    simpa [lift,exactPart] using (h 0).trans (show R ≤ 2 * R by linarith)
  have he (n : ℕ) : exactPart p j f n = lift p j f n - lift p 0 f n := by
    by_cases hn : n.factorization p = 0
    · simp [lift,exactPart,hn,Ne.symm hj]
    · simp [lift,exactPart,hn]
  simp_rw [he,sub_mul,sum_sub_distrib]
  exact (norm_sub_le _ _).trans ((add_le_add (h j) (h 0)).trans_eq (by ring))

lemma exactPart_sum (hp : p.Prime) (hj : j ∈ range (X+1)) (hs : s ⊆ Icc 1 X)
    (f g : ℕ → ℂ) :
    ∑ n ∈ s, exactPart p j f n * g n =
      ∑ m ∈ pieces X p j s, f m * g (p^j*m) := by
  rw [piece_sum hp hs,sum_eq_single_of_mem j hj]
  · refine sum_congr rfl fun m hm => ?_
    simp only [exactPart,val_mul hp j (mem_filter.mp hm).2.1,ite_true,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
  · intro i _ hi
    refine sum_eq_zero fun m hm => ?_
    simp only [exactPart,val_mul hp i (mem_filter.mp hm).2.1,ite_eq_right hi,zero_mul]

lemma typical_mul {m n : ℕ} (hd : m ∣ n) (ht : ASingle.Typical η H k m) :
    ASingle.Typical η H k n := by
  refine le_trans ht (card_le_card ?_)
  intro i hi
  obtain ⟨hi,hit⟩ := mem_filter.mp hi
  obtain ⟨p,hp,hpm⟩ := (hitH_iff_exists_poolH η H i m).mp hit
  exact mem_filter.mpr ⟨hi,(hitH_iff_exists_poolH η H i n).mpr ⟨p,hp,hpm.trans hd⟩⟩

lemma piece_tests (hp : p.Prime) (hj : j ∈ range (X+1)) (hs : s ⊆ Icc 1 X)
    (hl : 2 ≤ Real.log H) (ht : Tests η H k (B+1) s g) :
    Tests η H k B (pieces X p j s) (fun m => g (p^j*m)) := by
  rcases ht with hc|hc
  · left
    intro f hf hu hm
    rw [← exactPart_sum hp hj hs]
    have hl0 : 0 < Real.log H := by linarith
    refine (exactPart_bound hp j ⟨hf,hu,hm⟩ hc (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [pow_succ,← div_div,← mul_div_assoc,div_le_iff₀ hl0,mul_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · exact .inr (fun m hm ht => hc _ (mem_filter.mp hm).2.2
      (typical_mul (dvd_mul_left m (p^j)) ht))

end OGP.Shift
